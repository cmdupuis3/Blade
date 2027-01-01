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


class SlowRuns(unittest.TestCase):
    """Decision G1209: only a slow control stops a block; a slow run of an arm is set aside by one
    threshold in milliseconds for the whole block."""

    def session(self):
        s = run.Session.__new__(run.Session)
        s.warnings, s.flags, s.failures, s.serial_valid = [], [], [], {}
        s.opt = SimpleNamespace(drop_control_excursions=False)
        return s

    def judge(self, times):
        s, blk = self.session(), {}
        state = {arm: {"status": "ok", "samples": [
            dict(kind="warmup", round=None, ok=True, time_s=9.0, excursion_dropped=False)] + [
            dict(kind="round", round=i, ok=True, time_s=t, excursion_dropped=False) for i, t in enumerate(ts)]}
            for arm, ts in times.items()}
        with contextlib.redirect_stdout(io.StringIO()):
            s._set_stalls_aside(SimpleNamespace(name="dot"), run.Regime.parse("mt8-licensed-native"), blk, state)
        return blk, {arm: [x["round"] for x in e["samples"] if x["excursion_dropped"]] for arm, e in state.items()}

    def test_one_loss_is_judged_alike_in_a_fast_and_a_slow_arm(self):
        # 50 ms lost in an arm of 13 ms and in one of 66 ms: over 3x the median in the first alone
        blk, aside = self.judge({"fast": [.013, .063, .013, .013, .013], "slow": [.066, .066, .116, .066, .066]})
        self.assertEqual(aside, {"fast": [], "slow": []})
        self.assertAlmostEqual(blk["stall_threshold_s"], .132)
        blk, aside = self.judge({"fast": [.013, .163, .013, .013, .013], "slow": [.066, .066, .216, .066, .066]})
        self.assertEqual(aside, {"fast": [1], "slow": [2]})
        self.assertEqual([(x["arm"], x["round"]) for x in blk["excursions"]], [("fast", 1), ("slow", 2)])

    def test_any_number_of_slow_runs_stops_nothing(self):
        blk, aside = self.judge({"twin": [.006, .043, .043, .006, .006], "arm": [.011, .011, .011, .011, .06]})
        self.assertEqual(aside, {"twin": [1, 2], "arm": [4]})
        # the noise floor: a block of microseconds does not lose its runs to the timer
        self.assertEqual(self.judge({"a": [1e-4, 5e-3, 1e-4]})[1], {"a": []})

    def test_slow_runs_of_an_arm_do_not_end_the_session(self):
        s = self.session()
        s.run_timeout, s.affinity_for = lambda: 1.0, lambda regime: None
        s.blocks = [{}]
        a = run.ArmSpec.parse("blade-cpp")
        regime = run.Regime.parse("serial-licensed-native")
        state = {a.name: {"status": "ok", "samples": []}}
        times = iter([.01, .01, .01, .05, .06])
        with patch.object(run, "run_exe", side_effect=lambda *args: run.Sample(arm=a.name, ok=True, time_s=next(times), kind="round")):
            for rnd in range(5):
                s._run_validated(SimpleNamespace(name="dot", llvm_expected=True), regime, a, None, None, "round", rnd, state)
        self.assertEqual((state[a.name]["status"], len(state[a.name]["samples"]), s.failures), ("ok", 5, []))

    def test_a_slow_control_still_stops_the_block(self):
        s = self.session()
        slow = run.Sample(arm="compute", ok=True, time_s=.31, kind="control")
        live = {"rec": {"spec": {"name": "compute"}, "samples": [dict(ok=True, time_s=.1)] * 3, "per_block": {}},
                "b": None, "regime": run.Regime.parse("serial-licensed-native"), "ref": None, "k": None}
        s.run_timeout = lambda: 1.0
        s.affinity_for = lambda regime: None
        with patch.object(run, "run_exe", return_value=slow), self.assertRaises(run.SessionAbort):
            s.run_control(live, "control", 3, "dot/serial-licensed-native")

    def test_statistics_without_the_runs_set_aside(self):
        series = {"a": {0: 1.0, 1: 1.0, 2: 1.0}, "b": {0: 2.0, 1: 2.0, 2: 2.0, 3: 2.0, 4: 2.0, 5: 2.0}}
        boot = run.RoundBootstrap(series, 2000, 1)
        self.assertEqual(boot.ratio("b", "a", .1)["ci95"], [2.0, 2.0])   # draws with none of a's rounds included
        arm = dict(status="ok", stats=dict(n=3, median=1.), samples=[
            dict(kind="round", round=i, time_s=9. if i > 2 else 1., ok=True, excursion_dropped=i > 2) for i in range(5)])
        self.assertTrue(stats.complete_arm(arm, 5))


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
