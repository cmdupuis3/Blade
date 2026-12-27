"""Negative controls for publication eligibility, smoke diagnostics and timing drivers."""
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import run
import stats


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


rec = load("rec", run.BENCH_DIR / "recurrences" / "bench.py")
mk = run.REPO_DIR / "src" / "microkernels"
with patch.dict(sys.modules, {"fcntl": SimpleNamespace()}):
    campaign = load("campaign", mk / "campaign.py")
    sys.modules["campaign"] = campaign
    irregular = load("irregular", mk / "jobs_irregular.py")


class Smoke(unittest.TestCase):
    def test_production_gate(self):
        s = run.Session.__new__(run.Session)
        k = run.load_kernel(run.KERNELS_DIR / "antisym")
        s.opt = SimpleNamespace(kernels=[k], regimes=[run.Regime.parse("serial-licensed-native")],
                                size="full", arms=["blade-llvm"], mode="bench", skip_smoke_check=False,
                                drop_control_excursions=False, allow_unpinned=False)
        s.pins = run.Pins()
        s._evidence_hashes = lambda *args: {"hash": "current"}
        s.failures = []
        s.data = {"finished": "done"}
        s.blocks = [dict(kernel=k.name, size="smoke", regime=s.opt.regimes[0].name, diagnostic="cells",
                         checksum_reference=s.reference_for(k, "smoke")["_source"],
                         arms={"blade-llvm": {"status": "ok"}})]
        with tempfile.TemporaryDirectory() as tmp, patch.object(run, "SMOKE_EVIDENCE", Path(tmp) / "e.json"):
            s.bundle = Path(tmp)
            s.record_smoke_evidence()
            s.presession_checks()
            evidence = json.loads(run.SMOKE_EVIDENCE.read_text())
            key, entry = next(iter(evidence.items()))
            for change in (dict(pinned=False), dict(status="fallback"), dict(session_passed=False),
                           dict(diagnostic="pin-only"), dict(hashes={})):
                run.SMOKE_EVIDENCE.write_text(json.dumps({key: {**entry, **change}}))
                with self.subTest(change=change), self.assertRaises(run.HarnessError):
                    s.presession_checks()
            s.failures.append("failed sibling")
            s.record_smoke_evidence()
            self.assertEqual(json.loads(run.SMOKE_EVIDENCE.read_text()), {})

    def test_cell_mutations(self):
        from importlib.util import find_spec
        if not find_spec("numpy"):
            self.skipTest("numpy required for the independent dump comparator")
        validator = load("validate_A", run.VALIDATION_DIR / "validate_A.py")
        ref = [[0., 1.], [-1., 0.]]
        self.assertTrue(validator.compare(ref, ref, structural_zeros=True)["ok"])
        for mutated in ([[9., 1.], [-1., 0.]], [[0., -1.], [1., 0.]], [[0., float("nan")], [-1., 0.]],
                        [0., 1., -1., 0.], [[1e-20, 1.], [-1., 0.]]):
            with self.subTest(mutated=mutated):
                self.assertFalse(validator.compare(mutated, ref, structural_zeros=True)["ok"])
        mod = validator.ref_antisym
        original = mod.output(23, 11)
        bad = original.copy()
        bad[0, 0] = 9.
        checksum, input_checksum = mod.checksums(23, 11)
        vals = dict(L=bad.tolist(), l=validator.packed_reference(original, "anti2"),
                    checksum=checksum, input_checksum=input_checksum)
        with patch.object(validator, "run_blade", return_value=(vals, False)), contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(validator.main(["antisym"]), 1)


class Eligibility(unittest.TestCase):
    def test_breach_persists_and_resets(self):
        for medians in ((1., .92, 1.), (1.,)):
            s = run.Session.__new__(run.Session)
            s.flags, s.control_breach, s.data = [], None, {}
            control = dict(spec={"name": "memory"}, baseline=None, per_block={})
            s._ctl = [{"rec": control}]
            for i, med in enumerate(medians):
                control["per_block"]["gram/serial-licensed-native"] = {0: med}
                block = {"flags": []}
                s._statistics(SimpleNamespace(name="gram"), run.Regime.parse("serial-licensed-native"),
                              block, {}, None, True)
                self.assertEqual(block["suppressed"], i > 0)
                self.assertEqual(block["controls"]["memory"]["median"], med)

    def test_reingest(self):
        arm = dict(status="ok", samples=[dict(kind="round", round=i, time_s=1., ok=True) for i in range(3)],
                   stats=dict(n=3, median=1.), ratio=dict(verdict="win", ratio=2.))
        blocks = [dict(kernel=k, regime="serial", finished="done", arms={"a": arm}, rounds={"n": 3},
                       controls={"compute": {"median": m}}) for k, m in zip("zxy", [1., .92, 1.])]
        data = dict(mode="bench", finished="done", blocks=blocks)
        with tempfile.TemporaryDirectory() as tmp, patch.object(stats, "CSV", Path(tmp) / "stats.csv"):
            path = Path(tmp) / "session.json"
            path.write_text(json.dumps(data))
            self.assertEqual(stats.ingest([path]), 3)
            self.assertEqual([r["kernel"] for r in stats.load()], list("zxy"))
            self.assertEqual([r["verdict"] for r in stats.load()], ["win", "suppressed", "suppressed"])
            data["flags"] = ["tainted: --rounds 3 below minimum"]
            path.write_text(json.dumps(data))
            self.assertEqual(stats.ingest([path]), 0)
            self.assertTrue(all(r["verdict"] == "suppressed" and r["ratio"] == "2.0" for r in stats.load()))
            data["aborted"] = "thermal excursion"
            blocks[-1]["arms"] = {"a": {**arm, "stats": {}}}
            path.write_text(json.dumps(data))
            last = stats.rows_of(path)[-1]
            self.assertEqual(last["status"], "incomplete")
            self.assertIn("thermal excursion", last["note"])
            self.assertFalse(stats.complete_arm({**arm, "samples": arm["samples"][:2]}, 3))


class Campaign(unittest.TestCase):
    def test_scan_labels_come_from_measurements(self):
        line = "  17  1.2  2  3  4  5  6\n"
        check = "CHECK 17 yes:0 yes:0 NO:1e-12 yes:0 NO:1e-12 yes:0"
        self.assertEqual([r["bits"] for r in irregular.segscan(line + check)],
                         ["yes", "yes", "NO", "yes", "NO", "yes"])
        for bad in (line, line + check.replace("yes:0 yes:0", "yes:0 NO:9")):
            with self.assertRaises(RuntimeError):
                irregular.segscan(bad)

    def test_failed_process_and_incomplete_ingest(self):
        job = campaign.job("x", "x.c", lambda out: [campaign.row("a", out, "cell")], builds=["b"])
        with patch.object(campaign, "cmdline", return_value=([], "x")), patch.object(
                subprocess, "run", return_value=subprocess.CompletedProcess([], 1, "1.0", "")):
            with self.assertRaises(RuntimeError):
                campaign.once(job, "b")
        good = ([campaign.row("a", 1., "cell")], "1")
        args = SimpleNamespace(label="fixture", passes=5)
        with tempfile.TemporaryDirectory() as tmp, patch.object(campaign, "OUT", Path(tmp)), \
                patch.object(campaign, "cpu_lock", lambda _: contextlib.nullcontext()), \
                patch.object(campaign, "build", return_value=True), patch.object(campaign, "clock", return_value=1), \
                patch.object(campaign, "steal", return_value=(0, 1)), \
                patch.object(campaign.os, "getloadavg", return_value=(1,), create=True), \
                patch.object(campaign, "once", side_effect=[good, good, ValueError("parse failure"), good, good]), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(campaign.cmd_run(args, [job]), 1)
            raw = Path(tmp) / "raw-fixture.jsonl"
            lines = raw.read_text().splitlines()
            self.assertIn("parse failure", lines[3])
            with self.assertRaises(ValueError):
                campaign.collect("fixture")
            raw.write_text("\n".join(lines[:3] + lines[4:]))
            with self.assertRaises(ValueError):
                campaign.collect("fixture")


class Recurrence(unittest.TestCase):
    def test_no_surviving_subset_or_baseline_substitution(self):
        base = ("edit", "square", rec.BASELINES["edit"], "x", "d", 3.)
        candidate = ("edit", "square", "candidate", "y", "d", 3.)
        ok = subprocess.CompletedProcess([], 0, "d = 3\n", "")
        for runs, results in [([base, candidate], [ok, ok, ok, subprocess.CompletedProcess([], 0, "d = 4\n", "")]),
                              ([base, candidate], [ok, ok, subprocess.TimeoutExpired([], 1), ok]),
                              ([candidate], [ok, ok])]:
            out = io.StringIO()
            with patch.object(subprocess, "run", side_effect=results), contextlib.redirect_stdout(out):
                self.assertFalse(rec.measure(runs, ".", 2, 1))
            self.assertIn("comparison incomplete", out.getvalue())
            if len(runs) == 2:
                self.assertIn("n=1/2", out.getvalue())
