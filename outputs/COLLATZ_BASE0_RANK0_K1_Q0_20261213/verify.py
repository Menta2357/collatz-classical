"""Portable integrity, scope and affine-book checks. Python 3.10+."""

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


def image(tag, indices):
    side, var = tag
    offset, factor = (2,3) if side=="X" else (20,27)
    a, d = indices[var]
    return factor*a+offset, factor*d


def check_books(modules):
    series = base.read_json("data/books.json")
    expected = {
        "CollatzResidualBase0Rank0Phase103": ("j", {"a":[103,128],"b":[51,64]}, 4),
        "Base0K1FirstCut": ("q", {"a":[3249,3456],"b":[1925,2048]}, 3),
        "Base0K1Q0": ("z", {"a":[3249,679477248],"u":[405,84934656]}, 4),
    }
    require(series.keys()==expected.keys(), "Book modules")
    for module, data in series.items():
        source=compact(modules[module])
        param,indices=data["parameter"],data["indices"]
        require((param,indices,len(data["books"]))==expected[module],f"Affine families: {module}")
        for key,(a,d) in indices.items():
            require(f"def{key}({param}:Nat):={a}+{d}*{param}" in source,
                    f"Affine index definition: {module}.{key}")
        for name,origin,target,k,o,cost,word in data["books"]:
            x,dx=image(origin,indices)
            if isinstance(target,str):
                y,dy=image(target,indices)
                terminal=f"{target[0]}({target[1]}{param})"
            else:
                y,dy=target
                terminal=f"{y}+{dy}*{param}"
            require(len(word)==k,f"Physical clock: {module}.{name}")
            base.replay([x,dx,y,dy,word,o,cost])
            header=(f'theorem{name}({param}:Nat):Path({origin[0]}({origin[1]}{param}))'
                    f'{k}({terminal}){o}{cost}"{word}":=by')
            require(header in source,f"Lean book differs: {module}.{name}")
    first=series["Base0K1FirstCut"]["indices"]
    cut=series["Base0K1Q0"]["indices"]
    require(cut["a"]==[first["a"][0],first["a"][1]*196608] and 196608%3==0,
            "Complement index")
    require((first["b"][0]+1)%3==0 and first["b"][1]%3!=0, "First-cut ternary split")
    require(all(x<y for x,y in zip(cut["u"],cut["a"],strict=True)), "Strict source index")
    print("Eleven affine books checked against Lean, including both coefficients.")


def check_scope(modules,audits):
    final="CollatzResidualBase0Rank0K1Q0"
    text=compact(modules[final])
    require("theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔"
            "(∀i,i%2=1→Eligible0i→i%32≠15→¬Base0Direct27.Directi→"
            "¬Excludedi→i%128≠103→¬Retiredi→¬Removedi→Transferi)" in text,
            "Final residual guards")
    require("theorempending13617:13617%2=1∧Eligible013617∧13617%32≠15∧"
            "¬Base0Direct27.Direct13617∧¬Excluded13617∧13617%128≠103∧"
            "¬Retired13617∧¬Removed13617" in text,"Pending witness")
    require("defRetired(i:Nat):Prop:=∃q,q%3≠0∧i=aq" in compact(modules["Base0K1FirstCut"])
            and "defRemoved(i:Nat):Prop:=∃z,i=az" in compact(modules["Base0K1Q0"]),
            "K1 family exclusions")
    audits_final=audits[ROOT/"audit/AuditCollatzResidualBase0Rank0K1Q0.lean"]
    require(all(f"{final}.{name}" in audits_final for name in
                ("convergence_iff_exterior","fresh3249","pending13617")),"Final audit entries")
    require((13617-3249)==3*3456 and (13617-3249)%679477248!=0,"Pending parameter")
    print("Final guards, the two K1 families and pending13617 checked.")


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and run the independent audits.")
    args=parser.parse_args()
    base.check_manifest()
    modules,external=base.check_dependencies()
    audits=base.check_receipts(modules,external)
    check_books(modules)
    check_scope(modules,audits)
    if args.lean:
        base.rebuild(modules,audits)
