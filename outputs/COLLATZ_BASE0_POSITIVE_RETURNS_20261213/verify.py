"""Portable replay of two exact returns. Use Python 3.10+."""
import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

ROOT = Path(__file__).resolve().parent
parent = ROOT.parent / "COLLATZ_BASE0_CYLINDER45_20261213" / "verify.py"
if sha256(parent.read_bytes()).hexdigest() != "604e5eb204eb97349092ae7160dcc7732c2efa7edc3b6669c56fb208dd81c3b5":
    raise SystemExit("Unexpected version of the parent verifier.")
spec = spec_from_file_location("cylinder45", parent)
base = module_from_spec(spec)
spec.loader.exec_module(base)
base.ROOT = ROOT
require = base.require


def check_returns():
    rows = base.read_json("data/returns.json")
    text = "".join((ROOT/"lean/Base0PositiveReturns.lean").read_text().split())
    for row,(t,k,z,o) in zip(rows,[(4077317,23,1063,7),(13147821,24,15425,9)],strict=True):
        D, U = 2**k, 3**o
        require(0 < z < t and 0 < U < D, "Nondecreasing return")
        require(f"defsource{k}(j:Nat):={t}+{D}*j" in text
                and f"deftarget{k}(j:Nat):={z}+{U}*j" in text, "Parameter mismatch")
        require(set(row) == {"L", "S"}, "Two arms required")
        for tag,book in row.items():
            w,n,b,cost = book
            require((n,b)==(k,o), "Clock or odd count")
            base.follow(base.affine(tag,t,D), book, base.affine(tag,z,U))
            claim = (f'theorem row{k}{tag} (j : Nat) : Path ({tag} (source{k} j)) '
                     f'{k} ({tag} (target{k} j)) {o} {cost} "{w}" := by')
            require("".join(claim.split()) in text, "Path statement mismatch")
        equiv = f"theoremrow{k}I_equiv(j:Nat):I(source{k}j)↔I(target{k}j):=by"
        descent = f"theoremrow{k}Descent(j:Nat):target{k}j<source{k}j:=by"
        require(equiv in text and descent in text, "Return statement mismatch")
        print(f"Clock {k}: both affine paths verified. Parameter drop {t-z} + {D-U}*j.")


def check_audits(modules, external):
    records = base.read_json("receipts.json")
    require(set(records) == {"Base0PositiveReturns"}, "Unexpected release modules.")
    receipt = records["Base0PositiveReturns"]
    require(receipt["lean_version"] == "4.21.0" and receipt["independent_import"]
            and receipt["scope_status"].startswith("PASS"), "Missing Lean attestation.")
    for name, hexdigest in receipt["published_files"].items():
        base.checked_path(ROOT, name, hexdigest)
    audit = ROOT / "audit/AuditBase0PositiveReturns.lean"
    require(set(base.imports(audit)) <= set(modules) | external, "Audit dependency mismatch.")
    reported = base.axiom_reports(audit.with_suffix(".txt").read_text())
    require(reported and reported == receipt["axioms"]
            and all(set(ax) <= base.STANDARD for ax in reported.values()),
            "Unexpected axioms or audit record.")
    print(f"Lean audit transcript: {len(reported)} axiom reports.")
    return {audit: reported}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned closure and reimport the audit.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = check_audits(modules, external)
    check_returns()
    if args.lean:
        base.rebuild(modules, audits)
