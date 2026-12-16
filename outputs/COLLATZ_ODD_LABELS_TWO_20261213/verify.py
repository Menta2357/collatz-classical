"""Portable integrity, scope and physical-path checks. Python 3.10+."""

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


def check_rows(module, reports):
    source = "".join(module.read_text().split())
    rows = base.read_json("data/routes.json")
    require(base.digest(ROOT / "data/routes.json") ==
            "da860d29ddcfac2bd52f8f4d00c03a5d2b2163475245f9deeabbbecff0c0209c",
            "Input table fingerprint")
    phases = [row["a"] for row in rows]
    require(phases == [35,159,69,59,19,9,37,75,65], "Unexpected routed phases")
    for row in rows:
        a,yp,yd,steps,word = (row["a"],row["W"],row["slope"],row["k"],row["w"])
        b,br = divmod(yp-20,27)
        step,sr = divmod(yd,27)
        require(not br and not sr and b%2==1 and step%2==0 and 0<=b<a and 0<step<162,
                f"Price or parity for the source of {a}")
        require(steps==len(word) and word.count("O")==2 and row["mod"]==162 and row["new"],
                f"Clock or row type for {a}")
        cost = 0
        for k,letter in enumerate(word):
            if letter=="O":
                cost=3*cost+2**k
        base.replay([yp,yd,3*a+2,486,word,2,cost])
        statement=(f'theoremrow{a}(q:Nat):Path(Y({b}+{step}*q)){steps}'
                   f'(X({a}+162*q))2{cost}"{word}":=by')
        require(statement in source and f"LabelsOddTwo.row{a}" in reports,
                f"Lean book or audit differs for {a}")
    require("defExtraPhase(a:Nat):Prop:="+"∨".join(f"a%162={a}" for a in phases) in source,
            "The route rows differ from ExtraPhase.")
    require("defRoute(a:Nat):Prop:=a%27=23∨a%27=12∨ExtraPhasea" in source,
            "Route differs from the two old phases and nine new rows.")
    require("defExpandedOdd:Prop:=∀a:Nat,a%2=1→a%32≠13→"
            "(Routea→¬Base0Direct27.Directa→Transfera)∧(¬Routea→Converges(Ya))" in source,
            "Unexpected expanded residual")
    require("theoremcollatz_iff_expanded:LabelsOdd.Collatz↔ExpandedOdd" in source
            and "LabelsOddTwo.collatz_iff_expanded" in reports,"Expanded equivalence audit")
    require("theoremzeroStep(b:Nat):X(9*b+6)=Yb" in source
            and "theoremzeroSource{a:Nat}(odd:a%2=1)(phase:a%9=6):"
                "∃b:Nat,b<a∧b%2=1∧Xa=Yb" in source
            and "LabelsOddTwo.zeroSource" in reports,"Separate zero-source audit")
    require((3*9,3*6+2)==(27,20), "Zero-step identity")
    odd = set(range(1,162,2))
    old = {a for a in odd if a%27 in (12,23)}
    require(set(phases)<=odd and old.isdisjoint(phases) and
            len(old|set(phases))==15 and len(odd)==81,"Finite class count")
    require({a for a in phases if a%9==6}=={69,159},"Zero-source overlap")
    print("Nine affine books verified. Finite diagnostic: 15/81 before the mod-32 filter.")
    print("Expanded equivalence and separate zero-source lemma audited.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned sources and run independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    check_rows(modules["LabelsOddTwo"],audits[ROOT/"audit/AuditLabelsOddTwo.lean"])
    if args.lean:
        base.rebuild(modules, audits)
