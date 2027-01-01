"""Portable integrity, scope and arithmetic checks. Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
verifier = ROOT.parent / "COLLATZ_BASE0_RANKS_20261213" / "verify.py"
if sha256(verifier.read_bytes()).hexdigest() != "956089623f0d13ef3ddb64cfb08892cac0c5a67927942656018a94bd1de4ff0f":
    raise SystemExit("Unexpected version of the parent verifier.")
spec = spec_from_file_location("rank_verifier", verifier)
base = module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(base)
base.ROOT = ROOT
require = base.require


def compact(path):
    return "".join(path.read_text().split())


def check_cylinder(modules, audits):
    name = "CollatzResidualBase0Rank0Cylinder45"
    source = compact(modules[name])
    data = base.read_json("data/cylinder45.json")
    require("deforiginalA(t:Nat):=45+196608*t" in compact(modules["Base0Return45"]),
            "Original affine family")
    expected = [
        ("7113+2^48*j", 7113, 2**48, 1),
        ("3+2^109*j", 3, 2**109, 3),
        ("4+2^60*j", 4, 2**60, 4),
        ("2^40*(j+1)-2", 2**40-2, 2**40, 6),
        ("2^71*(j+1)-163", 2**71-163, 2**71, 5),
    ]
    require(data == {"original": [45,196608], "parameters": [
        {"lean":expr,"offset":start,"step":step,"mod8":residue}
        for expr,start,step,residue in expected
    ]}, "Unexpected integration data")
    exclusion = "defExcluded(i:Nat):Prop:=" + "∨".join(
        f"(∃j,i=originalA({expr}))" for expr,_,_,_ in expected
    )
    require(exclusion in source, "Exclusion list differs from the Lean definition.")
    require("defRemaining0:Prop:=∀i,i%2=1→Eligible0i→i%32≠15→¬Base0Direct27.Directi→"
            "¬Excludedi→Transferi" in source, "Historical residual guards changed.")
    require("theoremconvergence_iff_remaining:(∀n:Nat,0<n→Convergesn)↔Remaining0" in source,
            "Missing residual equivalence")
    reports = audits[ROOT / "audit" / f"Audit{name}.lean"]
    require(all(f"{name}.{thm}" in reports for thm in
                ("convergence_iff_remaining","restore","excluded_fresh",
                 "parameter_residues","original_injective")), "Incomplete integration audit")
    residues = set()
    for _,start,step,residue in expected:
        require(start>=0 and step>0 and step%8==0 and start%8==residue and residue not in residues,
                "Non-disjoint parameter progressions")
        residues.add(residue)
    a,d=data["original"]
    require(a%2==1 and d%2==0 and a%32!=15 and d%32==0 and (a+1)%3!=0 and d%3==0
            and (a+1)%8192!=0 and d%8192==0, "Original eligibility residues")
    print("Five disjoint parameter progressions and the integrated residual checked.")


def check_labels(modules, audits):
    name = "LabelsOdd"
    if name not in {p.stem[5:] for p in audits}:
        return
    source = compact(modules[name])
    reported = audits[ROOT / "audit" / "AuditLabelsOdd.lean"]
    require("defExteriorOddY:Prop:=∀a:Nat,a%2=1→a%32≠13→Converges(Ya)" in source
            and "theoremcollatz_iff_exterior:Collatz↔ExteriorOddY" in source
            and "LabelsOdd.collatz_iff_exterior" in reported,
            "Unexpected exterior label equivalence")
    require("defCollatz:Prop:=∀n:Nat,0<n→Convergesn" in source, "Unexpected convergence scope")
    books = [
        ("phase13_book", "Y(13+32*q)", "Y(7+18*q)", [371,864,209,486,"OOEE",2,5]),
        ("phase23_book", "Y(1+2*q)", "X(23+27*q)", [47,54,71,81,"O",1,1]),
        ("phase12_book", "Y(3+8*q)", "X(12+27*q)", [101,216,38,81,"OEE",1,1]),
    ]
    for theorem,origin,endpoint,book in books:
        word,odd,cost=book[-3:]
        if not (f"theorem{theorem}(q:Nat):Path({origin}){len(word)}({endpoint}){odd}{cost}"
                +f'"{word}"') in source:
            require(theorem!="phase13_book" and "LabelsOdd.collatz_iff_hybrid" not in reported,
                    f"Unexpected affine label path: {theorem}")
            continue
        base.replay(book)
    if "LabelsOdd.collatz_iff_hybrid" in reported:
        require("theoremcollatz_iff_hybrid:Collatz↔HybridOdd" in source
                and "defHybridOdd:Prop:=∀a:Nat,a%2=1→a%32≠13→"
                    "(a%27=23→¬Base0Direct27.Directa→Transfera)∧"
                    "(a%27=12→¬Base0Direct27.Directa→Transfera)∧"
                    "(a%27≠23→a%27≠12→Converges(Ya))" in source,
                "Unexpected hybrid hypotheses")
        print("Odd-label hybrid checked with the two transfer phases modulo 27.")
    require("LabelsOdd.powerWitness" in reported, "Power witness audit is missing.")
    require(all(any((pow(2,e,81)*u)%81==61 for e in range(1,55))
                for u in range(81) if u%3), "Mod-81 finite witness")
    print("Odd-label exterior and the finite mod-81 witness checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned sources and run independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    check_cylinder(modules, audits)
    check_labels(modules, audits)
    if args.lean:
        base.rebuild(modules, audits)
