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


def compact(path):
    return "".join(path.read_text().split())


def evaluate(x, word):
    start, odd, cost = x, 0, 0
    for i, letter in enumerate(word):
        require(letter in "EO" and x%2==(letter=="O"), f"Parity at {i}: {word}")
        if letter=="O":
            x=3*x+1
            odd+=1
            cost=3*cost+2**i
        x//=2
    require(x<<len(word)==3**odd*start+cost, f"Additive identity: {word}")
    return x,odd,cost


def check_direct(modules,audits):
    leaf="Base0K1Direct17"
    source=compact(modules[leaf])
    audit=audits[ROOT/f"audit/Audit{leaf}.lean"]
    data=base.read_json("data/controls.json")
    xp,yp,rows=data["prefix_x"],data["prefix_y"],data["controls"]
    residues=[r[0] for r in rows]
    require(data["height"]==18 and residues==[3985,23689,84687,28191], "Control domain")
    require("defResidue(M:Nat):Prop:="+"∨".join(f"M%131072={r}" for r in residues) in source,
            "The Lean guard differs from the checked suffixes.")
    signature=("theoremsameTerminalH(qHdM:Nat)(three:q%3=0)(large:18≤H)"
               "(odd:d%2=1)(entry:687+729*q=2^H*d)(cut:2*M+1=3^(H-7)*d)"
               "(residue:ResidueM):orbit(X(aq))(H+25)=orbit(Y(aq))(H+25)")
    require(signature in source and all(f"{leaf}.{name}" in audit for name in
            ("sameTerminalH","transferFamilyH","restore")), "Physical clock or audited hypotheses")
    require(f'theoremxPrefix(q:Nat):Path(X(aq))7(686+729*q)267"{xp}"' in source
            and f'Path(Y(aq))25(2^n*3^11*d-1)11634939"{yp}"' in source, "Prefix signatures")
    require(len(xp)==7 and len(yp)==25,"Prefix clocks")
    base.replay([9749,10368,686,729,xp,2,67])
    base.replay([20333985599,24461180928,107351081,129140163,yp,11,634939])
    for r,q,a,end,hi,lo,p,C,D in rows:
        H=data["height"]
        require(a==3249+3456*q and q%3==0 and q%196608==86841,"Original index")
        A=687+729*q
        d,rem=divmod(A,2**H)
        M=(3**(H-7)*d-1)//2
        require(not rem and d%2==1 and M%131072==r, "Height or residue")
        t=(M-r)//131072
        terminal0,_,_=evaluate(r,lo)
        stride=3**(p+7)
        require(terminal0+stride*t==end,"Affine suffix terminal")
        require(len(hi)==17 and len(lo)==17, "Suffix clocks")
        base.replay([2187*r+1093,2187*131072,terminal0,stride,hi,p,C])
        base.replay([r,131072,terminal0,stride,lo,p+7,D])
        suffix=(f'theoremsuffix{r}(t:Nat):Path(2187*({r}+131072*t)+1093)17'
                f'({terminal0}+{stride}*t){p}{C}"{hi}"∧'
                f'Path({r}+131072*t)17({terminal0}+{stride}*t){p+7}{D}"{lo}"')
        require(suffix in source and f"{leaf}.suffix{r}" in audit,"Suffix differs from its Lean book")
        full_x=xp+"O"*H+"E"+hi
        full_y=yp+"O"*(H-18)+"E"+lo
        require(len(full_x)==len(full_y)==H+25, "Original clocks")
        require(evaluate(3*a+2,full_x)[0]==evaluate(27*a+20,full_y)[0]==end,
                f"Physical control at residue {r}")
    print("Two affine prefixes, eight suffix books and four full H=18 controls checked.")


def check_scope(modules,audits):
    final="CollatzResidualBase0Rank0K1Direct17"
    source=compact(modules[final])
    require("theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔"
            "(∀i,i%2=1→Eligible0i→i%32≠15→¬Base0Direct27.Directi→"
            "¬Excludedi→i%128≠103→¬Retiredi→¬Base0K1Q0.Removedi→"
            "¬Base0K1Q3.Removedi→¬Base0K1Q6.Removedi→¬Removedi→Transferi)" in source,
            "Final residual guards")
    require("theorempending34353:34353%2=1∧Eligible034353∧34353%32≠15∧"
            "¬Base0Direct27.Direct34353∧¬Excluded34353∧34353%128≠103∧¬Retired34353∧"
            "¬Base0K1Q0.Removed34353∧¬Base0K1Q3.Removed34353∧"
            "¬Base0K1Q6.Removed34353∧¬Removed34353" in source,"Pending witness")
    report=audits[ROOT/f"audit/Audit{final}.lean"]
    require(all(f"{final}.{name}" in report for name in
                ("convergence_iff_exterior","fresh440797575220785","pending34353")), "Final audit")
    require(34353==3249+3456*9 and (687+729*9)%2**18!=0,"Pending height")
    print("Integrated transfer residual and pending34353 checked.")


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and run the independent audits.")
    args=parser.parse_args()
    base.check_manifest()
    modules,external=base.check_dependencies()
    audits=base.check_receipts(modules,external)
    check_direct(modules,audits)
    check_scope(modules,audits)
    if args.lean:
        base.rebuild(modules,audits)
