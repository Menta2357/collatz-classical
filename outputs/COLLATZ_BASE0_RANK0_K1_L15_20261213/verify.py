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
    return x


def check_leaf(modules,audits,data):
    name="Base0K1L15"
    source=compact(modules[name])
    require("defReserve(qndt:Nat):Prop:=q%3=0∧d%2=1∧687+729*q=2^(18+n)*d∧"
            "2*Mt+1=3^(11+n)*d∧t%2=1" in source,"Reserve conditions")
    require("defM(t:Nat):=3985+32768*t" in source and "defe(t:Nat):=266+2187*t" in source
            and "defR(hδ:Nat):=3^h*δ" in source and "defb(hδ:Nat):=(Rhδ-9)/12" in source,
            "Affine coordinates or return index")
    require("defBranch(hδ:Nat):Prop:=Rhδ%4=3∨(Rhδ%4=1∧bhδ%4=3∧bhδ%32≠15∧"
            "bhδ%128≠103∧bhδ%128≠127)" in source
            and "defGood(qndthδ:Nat):Prop:=Reserveqndt∧1≤h∧δ%2=1∧et+1=2^h*δ∧Branchhδ"
            in source,"Branch or height hypotheses")
    require("orbit(X(aq))(n+h+43)=orbit(Y(aq))(n+h+43)" in source
            and "orbit(X(aq))(n+h+43)=X(bhδ)∧orbit(Y(aq))(n+h+43)=Y(bhδ)" in source
            and "theoremtransferReturn(rem:Remaining0)" in source,"Branch type or clock")
    reports=audits[ROOT/f"audit/Audit{name}.lean"]
    require(all(f"{name}.{thm}" in reports for thm in
                ("sameDirect","transferDirect","returnCuts","transferReturn","physicalRuns","restore")),
            "Missing physical or transfer audit")
    headers={
        "low15":'theoremlow15(t:Nat):Path(Mt)15(3*et+2)868815"OEOEEOEOEOOOEEO"',
        "high15":'theoremhigh15(t:Nat):Path(2187*Mt+1093)15(et)00"EEEEEEEEEEEEEEE"',
        "directEO":'theoremdirectEO(k:Nat):Path(2+4*k)2(2+3*k)12"EO"',
        "directEE":'theoremdirectEE(k:Nat):Path(8+12*k)2(2+3*k)00"EE"',
        "returnEE":'theoremreturnEE(v:Nat):Path(8+12*v)2(Xv)00"EE"',
        "returnEO":'theoremreturnEO(v:Nat):Path(26+36*v)2(Yv)12"EO"',
    }
    wanted={
        "low15":[3985,32768,800,6561,"OEOEEOEOEOOOEEO",8,68815],
        "high15":[8716288,71663616,266,2187,"E"*15,0,0],
        "directEO":[2,4,2,3,"EO",1,2],"directEE":[8,12,2,3,"EE",0,0],
        "returnEE":[8,12,2,3,"EE",0,0],"returnEO":[26,36,20,27,"EO",1,2],
    }
    require(data["affine_books"]==wanted,"Unexpected affine books")
    for book,header in headers.items():
        require(header in source,f"Signature differs for {book}")
        base.replay(wanted[book])
    return wanted


def check_witnesses(modules,data,books):
    name="CollatzResidualBase0Rank0K1L15"
    source=compact(modules[name])
    xp="OEEEEEO"
    yp="OOOOOOEEOEEOOEEOEEOEEEEEE"
    direct17=compact(modules["Base0K1Direct17"])
    require(f'Path(X(aq))7(686+729*q)267"{xp}"' in direct17
            and f'Path(Y(aq))25(2^n*3^11*d-1)11634939"{yp}"' in direct17,"Inherited prefix signatures")
    require(set(data["witnesses"])=={"direct","return"},"Witness branches")
    for branch,witness in data["witnesses"].items():
        fields=[witness[k] for k in ("q","n","d","t","h","delta")]
        q,n,d,t,h,delta=fields
        good=f"theoremwitness{branch.title()}Good:Good"+"".join(str(v) for v in fields)+":=by"
        require(good in source, f"Lean witness differs: {branch}")
        H=18+n
        a=3249+3456*q
        M,e=3985+32768*t,266+2187*t
        R=3**h*delta
        require(q%3==0 and d%2==1 and 687+729*q==2**H*d and 2*M+1==3**(H-7)*d
                and t%2==1,"Reserve")
        require(2187*M+1093==2**15*e and e%2==1 and
                1<=h and delta%2==1 and e+1==2**h*delta,"Exact valuations")
        require(f"theoremfresh{a}:" in source, f"Missing freshness witness: {a}")
        if branch=="direct":
            require(R%4==3,"Direct branch")
            x_tail,y_tail="EO","EE"
            x_want=y_want=(3*R-1)//4
        else:
            b,remainder=divmod(R-9,12)
            require(R%4==1 and remainder==0 and b%3==0 and b%4==3 and
                    b%32!=15 and b%128 not in (103,127),"Return branch filters")
            x_tail,y_tail="EE","EO"
            x_want,y_want=3*b+2,27*b+20
        x_word=xp+"O"*H+"E"+books["high15"][4]+"O"*h+x_tail
        y_word=yp+"O"*(H-18)+"E"+books["low15"][4]+"O"*h+y_tail
        require(len(x_word)==len(y_word)==H+h+25,"Original clocks")
        require((evaluate(3*a+2,x_word),evaluate(27*a+20,y_word))==(x_want,y_want),
                f"Both original trajectories: {branch}")
        print(f"{branch}: reproduced both original trajectories with H={H}, h={h}, clock={H+h+25}.")


def check_scope(modules,audits):
    final="CollatzResidualBase0Rank0K1L15"
    source=compact(modules[final])
    require("theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔"
            "(∀i,i%2=1→Eligible0i→i%32≠15→¬Base0Direct27.Directi→"
            "¬Excludedi→i%128≠103→¬Retiredi→¬Base0K1Q0.Removedi→"
            "¬Base0K1Q3.Removedi→¬Base0K1Q6.Removedi→¬Base0K1Direct17.Removedi→"
            "¬Removedi→Transferi)" in source, "Final residual guards")
    require("¬Base0K1Q6.Removed34353∧¬Base0K1Direct17.Removed34353∧¬Removed34353" in source,
            "Pending witness")
    report=audits[ROOT/f"audit/Audit{final}.lean"]
    require(all(f"{final}.{name}" in report for name in
                ("convergence_iff_exterior","fresh106066481609150001",
                 "fresh160927713788661297","pending34353")),"Final audit")
    require(34353==3249+3456*9 and (687+729*9)%2**18!=0,"Pending height")
    print("Integrated transfer residual, both fresh witnesses and pending34353 checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and run the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    data = base.read_json("data/controls.json")
    books = check_leaf(modules, audits, data)
    check_witnesses(modules, data, books)
    check_scope(modules, audits)
    if args.lean:
        base.rebuild(modules, audits)
