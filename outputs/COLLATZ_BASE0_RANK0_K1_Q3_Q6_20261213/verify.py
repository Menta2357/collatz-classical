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


def check_books(modules,audits):
    series = base.read_json("data/books.json")
    expected = {
        "Base0K1Q3": ([3,3*2**64], [1245,17487292477909572255744], 1024, 640),
        "Base0K1Q6": ([6,3*2**52], [7105,13835058055282163712], 32, 9),
    }
    require(series.keys()==expected.keys(), "Book modules")
    names = [("aX","Xa"),("uX","Xu"),("aY","Ya"),("uY","Yu")]
    for module, data in series.items():
        source=compact(modules[module])
        q,aux,modulus,neighbor=expected[module]
        i,di=3249+3456*q[0],3456*q[1]
        u,du=aux
        indices=data["indices"]
        require(data["q"]==q and indices=={"a":[i,di],"u":aux},f"Affine families: {module}")
        for key,(a,d) in {"q":q,**indices}.items():
            require(f"def{key}(z:Nat):={a}+{d}*z" in source,f"Affine index definition: {module}.{key}")
        require(0<u<i and 0<du<di and u%4==1 and du%4==0,f"Strict price and odd source: {module}")
        require(q[1]%196608==0 and (81*((u-1)//4)+25)%modulus==neighbor
                and (81*(du//4))%modulus==0, f"Parameter and neighbor phases: {module}")
        books=data["books"]
        require([tuple(row[:2]) for row in books]==names,f"Physical book order: {module}")
        require(books[0][2]==books[1][2] and books[2][2]==books[3][2],f"Two meetings: {module}")
        reports=audits[ROOT/f"audit/Audit{module}.lean"]
        for name,origin,(y,dy),k,o,cost,word in books:
            x,dx=image(origin,indices)
            require(len(word)==k,f"Physical clock: {module}.{name}")
            base.replay([x,dx,y,dy,word,o,cost])
            header=(f'theorem{name}(z:Nat):Path({origin[0]}({origin[1]}z))'
                    f'{k}({y}+{dy}*z){o}{cost}"{word}":=by')
            require(header in source and f"{module}.{name}" in reports,f"Lean book or audit: {module}.{name}")
    print("Eight affine books checked against Lean, including both coefficients.")


def check_scope(modules,audits):
    final="CollatzResidualBase0Rank0K1Q6"
    text=compact(modules[final])
    require("theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔"
            "(∀i,i%2=1→Eligible0i→i%32≠15→¬Base0Direct27.Directi→"
            "¬Excludedi→i%128≠103→¬Retiredi→¬Base0K1Q0.Removedi→¬Base0K1Q3.Removedi→"
            "¬Removedi→Transferi)" in text, "Final residual guards")
    require("theorempending34353:34353%2=1∧Eligible034353∧34353%32≠15∧"
            "¬Base0Direct27.Direct34353∧¬Excluded34353∧34353%128≠103∧¬Retired34353∧"
            "¬Base0K1Q0.Removed34353∧¬Base0K1Q3.Removed34353∧¬Removed34353" in text,
            "Pending witness")
    for module, fresh, pending in [
        ("CollatzResidualBase0Rank0K1Q3","fresh13617","pending23985"),
        (final,"fresh23985","pending34353"),
    ]:
        recorded=audits[ROOT/f"audit/Audit{module}.lean"]
        require(all(f"{module}.{name}" in recorded for name in
                    ("convergence_iff_exterior",fresh,pending)),f"Integrated audit: {module}")
    require(34353==3249+3456*9 and 9%3==0 and 9%196608 not in (0,3,6),"Pending parameter")
    print("Final guards, the two K1 families and pending34353 checked.")


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and run the independent audits.")
    args=parser.parse_args()
    base.check_manifest()
    modules,external=base.check_dependencies()
    audits=base.check_receipts(modules,external)
    check_books(modules,audits)
    check_scope(modules,audits)
    if args.lean:
        base.rebuild(modules,audits)
