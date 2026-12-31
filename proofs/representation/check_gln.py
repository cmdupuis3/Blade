"""Check the direct proof against the matrix definitions from a local gln checkout.

Run after lake build. The extracted module lives only in a temporary directory.
"""

import argparse
from pathlib import Path
import subprocess
import tempfile


PACKAGE = Path(__file__).resolve().parent
SOURCE = Path("AnabelianGeometry/Foundations/GaloisRepresentations/Purity/SymmetricPowerTraces.lean")
NAMESPACE = "PadicSections.G.PurityGeneralLinear.SymmetricPowerTraces"

ADAPTER = """
namespace PadicSections.G.PurityGeneralLinear.SymmetricPowerTraces
open BladeRep

theorem blade_eq {n : ℕ} {F : Type} [CommRing F] (k : ℕ) (A : Mat n F) :
    MatrixSymmetricPowerHom k A = symHom k A := by
  ext s t
  change row A (ou s) t = row A (BladeRep.repr s) t
  exact congrFun (row_congr A ((show orbit (ou s) = s from sym_class_representative s).trans
    (orbit_repr s).symm)) t

theorem roots_direct {n : ℕ} {F : Type} [Field F] [IsAlgClosed F]
    (k : ℕ) (A : Mat n F) {I : Type} [Fintype I] [DecidableEq I] (e : SIdx n k ≃ I) :
    (Matrix.reindex e e (MatrixSymmetricPowerHom k A)).charpoly.roots =
      eigenProducts k A.charpoly.roots := by
  rw [Matrix.charpoly_reindex, blade_eq, sym_eigenvalues]

end PadicSections.G.PurityGeneralLinear.SymmetricPowerTraces
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gln", type=Path, help="directory containing AnabelianGeometry")
    args = parser.parse_args()
    source = (args.gln / SOURCE).read_text(encoding="utf-8")
    # Keep eqv through sy_apply verbatim. Omit the application-specific imports
    # and proofs about l-adic traces, which require the rest of the gln project.
    start = source.index("theorem eqv ")
    stop = source.index("theorem sy_diag_of_blockTriangular", start)
    core = source[start:stop]
    if "def MatrixSymmetricPowerHom " not in core or "theorem sy_apply " not in core:
        parser.error("unexpected gln definition layout")
    with tempfile.TemporaryDirectory(dir=PACKAGE / ".lake") as tmp:
        check = Path(tmp) / "CheckGln.lean"
        check.write_text(
            f"import BladeRep.Spectrum\nnoncomputable section\nopen Classical Polynomial\n"
            f"namespace {NAMESPACE}\n{core}\nend {NAMESPACE}\n{ADAPTER}",
            encoding="utf-8",
        )
        subprocess.run(["lake", "env", "lean", str(check)], cwd=PACKAGE, check=True)
    print("Verified blade_eq and roots_direct against", args.gln / SOURCE)


if __name__ == "__main__":
    main()
