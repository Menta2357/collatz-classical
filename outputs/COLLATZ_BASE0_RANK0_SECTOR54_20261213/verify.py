"""Verify the certified 9 mod 54 package with Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
verifier = ROOT.parent / "COLLATZ_BASE0_RANK0_Q12_UNIFORME49_20261213" / "verify.py"
if sha256(verifier.read_bytes()).hexdigest() != "b38d8094e9e8058a3afafecddd0aac12226e6647d72bb2363b5cd83f91f8795c":
    raise SystemExit("Unexpected version of the parent verifier.")
spec = spec_from_file_location("uniform_verifier", verifier)
parent = module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(parent)
base = parent.base
base.ROOT = ROOT
require = base.require
compact = parent.compact
PHASE63 = "CollatzResidualBase0Rank0Phase63"
PHASE117 = "CollatzResidualBase0Rank0Phase117"
PAIR = "Base0K1117EvenReturn"
NEIGHBORS = "Base0K63117Neighbors"
ORDER = "Base0K63117Order"
LIFT1 = "CollatzResidualBase0Rank0Q12Lift1"
BOOK_COUNTS = {PHASE63: 22, PHASE117: 72, PAIR: 7, NEIGHBORS: 5, ORDER: 2}
PATH = re.compile(
    r'^(?:private )?theorem (\w+) \((\w+) : Nat\) :\s+Path (.+?)\s+'
    r'(\d+)\s+(.+?)\s+(\d+) (\d+)\s+"([EO]*)" := by$', re.M
)


def check_imports(modules, names):
    reached = set()

    def visit(name):
        if name in modules and name not in reached:
            reached.add(name)
            for imported in base.imports(modules[name]):
                visit(imported)

    visit(ORDER)
    require(set(names) == set(BOOK_COUNTS) and reached == modules.keys() and len(reached) == 266,
            "The five release modules and all pinned imports reach the order module")


def read_books(path, a117):
    source = path.read_text().replace("CollatzResidualBase0Rank0Phase117.a ", "originalPhase117 ")
    defs = parent.definitions(source)
    defs["originalPhase117"] = a117
    books = {}
    for name, var, origin, clock, terminal, odds, cost, word in PATH.findall(source):
        require(int(clock) == len(word) and name not in books, f"Clock or duplicate: {path.name}.{name}")
        row = (*parent.point(origin, var, defs), *parent.point(terminal, var, defs),
               word, int(odds), int(cost))
        base.replay(row)
        books[name] = row
    return books


def check_books(modules, names):
    a117 = parent.definitions(modules[PHASE117].read_text())["a"]
    require(a117 == (117, 162), "Original 117 progression")
    all_books = {name: read_books(modules[name], a117) for name in names}
    for name, books in all_books.items():
        require(len(books) == BOOK_COUNTS[name], f"Complete fixed Path set: {name}")
    rows = base.read_json("checks/BOOKS117.json")
    require(len(rows) == 7 and sum(len(r["links"]) for r in rows) == 36
            and sum(len(r["sources"]) for r in rows) == 29, "Exhaustive 117 ledger")
    used = set()
    books117 = all_books[PHASE117]
    for row in rows:
        for index, pair in enumerate(row["links"]):
            for side, arm in zip("LR", pair, strict=True):
                name = f"r{row['n0']}_{index}{side}"
                book = (*arm["start"], *arm["end"], arm["word"], arm["odds"], arm["add"])
                require(books117[name] == book and len(book[4]) == arm["clock"],
                        f"The portable ledger differs from Lean: {name}")
                used.add(name)
    require(len(used) == len(books117) == 72, "Exact matching 117 Path set")
    print(f"Replayed {sum(map(len, all_books.values()))} fixed Path declarations. All 72 117 arms match BOOKS117.json.")
    if ORDER in names:
        for book in (
            (147, 256, 83, 144, "OOEE", 2, 5),
            (437, 768, 82, 144, "OEEE", 1, 1),
            (147, 256, 47, 81, "OOEEOOEE", 4, 125),
            (437, 768, 47, 81, "OEEEEOEO", 3, 233),
        ):
            base.replay(book)
        print("Replayed the two odd A exit books and both full eight-step books.")


def check_scope(modules, audits):
    previous = compact(modules[LIFT1].read_text())
    prefix = "theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔("
    original = previous.split(prefix, 1)[1].split("):=", 1)[0]
    p63, p117, pair, neighbors = (compact(modules[name].read_text())
                                for name in (PHASE63, PHASE117, PAIR, NEIGHBORS))
    require("defRemaining0:Prop:="+original.replace("→Transferi", "→¬Removedi→Transferi") in p63,
            "63 preserves the exterior of LIFT1")
    reduced = original.replace("→Transferi", f"→¬{PHASE63}.Removedi→¬Removedi→Transferi")
    require(prefix+reduced+"):=" in p117, "117 preserves the preceding filters")
    require("theoremsupport_iff(i:Nat):Removedi↔i%2=1∧i%81=63" in p63
            and "theoremreentry_iff(j:Nat):uj%54=9↔j%9=4" in p63
            and "theoremsupport_iff(i:Nat):Removedi↔i%2=1∧i%81=36" in p117
            and "theoremtransferK1(rem:Remaining0)(n:Nat):Transfer(9+54*n)" in p117,
            "Sector and reentry guards")
    require("theoremmeet(Mev:Nat)(he:3≤e)(hv:0<v)(_odd:v%2=1)" in pair
            and "theoremreturned(Mev:Nat)(he:3≤e)(hv:0<v)(_odd:v%2=1)" in pair
            and "(entry:M+2=2^(e+1)*v)(phase:(3^(e-1)*v)%4=1)" in pair
            and "(entry:M+2=2^(e+1)*v)(phase:(3^(e-1)*v)%4=3)" in pair,
            "Local even-pair guards")
    require("defK(nv:Nat):Nat:=1+2*4^(n+1)*v" in neighbors
            and "defT(nv:Nat):Nat:=3^(n+2)*v" in neighbors
            and "theoremstrictRank(nv:Nat)(hv:0<v):2*(Tnv+2)<3*Knv" in neighbors
            and "theoremmeetFromK(nv:Nat)(phase:(Tnv)%16=1)" in neighbors
            and "theoremmeetFromA(j:Nat)(phase:(3*j)%16=1)" in neighbors, "Exact neighboring-pair guards")
    order = compact(modules[ORDER].read_text())
    require("defobligationRank(i:Nat):Nat:=ifi%54=9then1else0" in order
            and "obligationRanki<obligationRanka→Transferi" in order
            and "theoremremainingFromLower(n:Nat)(low:Lower(9+54*n))" in order
            and "theoremhistorical117Books(jnv:Nat)(entry:530+729*j=Base0K63117Neighbors.Knv)" in order,
            "Two-level obligation rank and the historical entry guard")
    require("theoremoddAAdjacent(j:Nat):Book(147+256*j)4(83+144*j)25∧"
            "Book(3*(147+256*j)-4)4(82+144*j)11" in order
            and "theoremoddAMeet(j:Nat):Book(147+256*j)8(47+81*j)4125∧"
            "Book(3*(147+256*j)-4)8(47+81*j)3233" in order, "Odd A books and clock")
    required = {
        PHASE63: ("restore", "remaining_iff", "reentry_iff", "convergence_iff_remaining"),
        PHASE117: ("transferK1", "convergence_iff_exterior", "fresh117"),
        PAIR: ("meet", "returned", "meetReversed", "returnedReversed"),
        NEIGHBORS: ("adjacentBooks", "strictRank", "meetFromK", "meetFromA"),
        ORDER: ("remainingFromLower", "transferK1Books", "historical63ToA", "historical117Books",
                "historical117Adjacent", "oddAMeet"),
    }
    for module, theorems in required.items():
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{theorem}" in report for theorem in theorems), f"Independent audit: {module}")
    print("Both exterior reductions, local meeting guards, and the conditional obligation rank checked.")


def run_replays():
    for name in ("exact63.py", "exact117.py", "audit117.py", "neighbors.py"):
        result = subprocess.run([sys.executable, "-IB", str(ROOT/"checks"/name)], check=True,
                                capture_output=True, text=True)
        if name == "audit117.py":
            print(result.stdout.strip())
        else:
            print(f"{name}: PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned closure and rerun the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    names = base.read_json("receipts.json")
    check_imports(modules, names)
    check_books(modules, names)
    check_scope(modules, audits)
    run_replays()
    if args.lean:
        base.rebuild(modules, audits)
