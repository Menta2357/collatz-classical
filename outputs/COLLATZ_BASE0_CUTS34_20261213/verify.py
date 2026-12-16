"""Portable replay of the two new pairs. Use Python 3.10+."""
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


def check_cuts():
    rows = base.read_json("data/cuts.json")
    expected = [
        (3, 109, 2463, 3**8 * 2**106, [(314, 3**73), (1, 2**58 * 3**31)]),
        (4, 60, 435, 3**15 * 2**43, [(380, 3**42), (1, 2**7 * 3**32)]),
    ]
    text = (ROOT / "lean/Base0Cuts34.lean").read_text()
    for row, (t, h, u, v, targets) in zip(rows, expected, strict=True):
        require((row["t"], row["h"], row["u"], int(row["slope"])) == (t,h,u,v),
                "Incorrect starting class or auxiliary index.")
        D = 2**h
        require([tuple(map(int,p)) for p in row["terminals"]] == targets, "Incorrect target")
        a, A = 45 + 196608*t, 196608*D
        b, B = 25 + 110592*t, 110592*D
        require(0 < u < a and 0 < v < A and 0 < b < a and 0 < B < A, "Strict price failed.")
        require(v % (8192*3) == 0 and u % 4 == 3 and u % 32 != 15
                and (u+1) % 3 != 0 and (u+1) % 8192 != 0, "Ineligible auxiliary.")
        starts = [base.affine("L",t,D), base.affine("X",u,v),
                  base.affine("S",t,D), base.affine("Y",u,v)]
        for n, (book, start) in enumerate(zip(row["books"], starts, strict=True)):
            base.follow(start, book, targets[n//2])
            word, clock, odd, cost = book
            tag = "LXSY"[n]
            k, slope = (t,D) if tag in "LS" else (u,v)
            end, step = targets[n//2]
            statement = (f'theorem cut{t}{tag} (j : Nat) : Path ({tag} ({k}+{slope}*j)) '
                         f'{clock} ({end}+{step}*j) {odd} {cost} "{word}" := by')
            require("".join(statement.split()) in "".join(text.split()), "Incorrect Lean statement.")
            require(clock == len(word) and odd == word.count("O"), "Incorrect clocks.")
        index = f"originalA ({t}+{D}*j)"
        conclusion = f"theorem cut{t}Transfer (j : Nat) (small : SmallIH ({index})) : Transfer ({index}) :="
        require("".join(conclusion.split()) in "".join(text.split()), "Unexpected final hypothesis.")
        print(f"t = {t} mod 2^{h}: four paths, two common cuts, eligibility and strict prices pass.")


def check_audits(modules, external):
    records = base.read_json("receipts.json")
    require(set(records) == {"Base0Cuts34"}, "Unexpected release modules.")
    receipt = records["Base0Cuts34"]
    require(receipt["lean_version"] == "4.21.0" and receipt["independent_import"]
            and receipt["scope_status"].startswith("PASS"), "Missing Lean attestation.")
    for name, hexdigest in receipt["published_files"].items():
        base.checked_path(ROOT, name, hexdigest)
    audit = ROOT / "audit/AuditBase0Cuts34.lean"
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
    check_cuts()
    if args.lean:
        base.rebuild(modules, audits)
