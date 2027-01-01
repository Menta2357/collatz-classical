"""Verify the oriented Q12 H3 release with Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import re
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
PARENT = "CollatzResidualBase0Rank0Q12H4H3_52"
ODD = "CollatzResidualBase0Rank0Q12H3Odd"
FINAL = "CollatzResidualBase0Rank0Q12H3Complete"
PRIOR_RECEIPT = "5deaced1899eb38c4f42cbd63b20258b81484f303068d66be172045b9ddfe2ed"
FINAL_RECEIPT = "bcbfaf39c8887dea588fe728a2fe78c5a4a257ab21fe2e30814656ba964a3fb1"

AFFINE = re.compile(r"^def (\w+) \(([jz]) : Nat\) := (\d+\+\d+\*\2)$", re.M)
PATH = re.compile(
    r'^theorem (\w+) \(([jz]) : Nat\) :\s+Path \(([XY]) \((.+?)\)\) '
    r'(\d+) \((.+)\) (\d+) (\d+)\s+"([EO]*)" := by$', re.M
)


def compact(text):
    return "".join(text.split())


def physical_books(path):
    source = path.read_text()
    definitions = {name: base.affine(expr, var, {}) for name, var, expr in AFFINE.findall(source)}
    paths = PATH.findall(source)
    require(len(paths) == len(re.findall(r"^\s*Path \([XY] \(", source, re.M)),
            f"Missing physical Path: {path.name}")
    for name, var, arm, index, clock, terminal, odds, cost, word in paths:
        require(int(clock) == len(word), f"Clock: {path.name}.{name}")
        start = base.from_index(arm, base.affine(index, var, definitions))
        end = base.affine(terminal, var, {})
        yield name, (*start, *end, word, int(odds), int(cost))


def check_books(modules, released):
    count = 0
    for name in released:
        rows = list(physical_books(modules[name]))
        require(len({theorem for theorem, _ in rows}) == len(rows), f"Duplicate book: {name}")
        for _, row in rows:
            base.replay(row)
        count += len(rows)
    require(count == 1763, "New affine book count")
    source = modules["Base0Q12H3Inputs"].read_text()
    uses = set(re.findall(r"\((r94[LR][0-8]) j\)", source))
    require(uses == {f"r94{side}{j}" for side in "LR" for j in range(9)}, "Inherited books used in transfer94_96")
    inherited = dict(base.declared_books(modules["Base0RankStage1"]))
    for name in sorted(uses):
        base.replay(inherited[name])
    print("Replayed 1,763 new affine books and 18 inherited books for transfer94_96.")


def check_graph(assets, modules):
    releases = {receipt["receipt_sha256"]: (name, receipt) for name, receipt in assets.items()}
    require(len(releases) == len(assets) == 30 and releases[FINAL_RECEIPT][0] == FINAL,
            "Release receipt count and root")
    reachable = set()
    terminal = set()

    def visit_receipt(digest):
        if digest == PRIOR_RECEIPT:
            terminal.add(digest)
        elif digest not in reachable:
            reachable.add(digest)
            _, receipt = releases[digest]
            for parent in receipt["parent_receipts_sha256"]:
                visit_receipt(parent)

    visit_receipt(FINAL_RECEIPT)
    require(reachable == releases.keys() and terminal == {PRIOR_RECEIPT}, "Connected receipt graph")
    reachable_sources = set()

    def visit_source(name):
        if name in modules and name not in reachable_sources:
            reachable_sources.add(name)
            for imported in base.imports(modules[name]):
                visit_source(imported)

    visit_source(FINAL)
    require(reachable_sources == modules.keys() and len(reachable_sources) == 247,
            "Exact source closure of final integration")
    prior = ROOT.parent / "COLLATZ_BASE0_RANK0_Q12_H5_H4_H3_52_20261213" / "receipts.json"
    old = json.loads(prior.read_text())[PARENT]
    require(old["receipt_sha256"] == PRIOR_RECEIPT, "Previously published parent receipt")
    print("The 30 release receipts and all 247 sources reach the final integration.")


def exterior(source):
    prefix = "theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔(∀i,"
    header = compact(source).split(prefix, 1)
    require(len(header) == 2 and "→Transferi):=" in header[1], "Exterior signature")
    return header[1].split("→Transferi):=", 1)[0].split("→")


def check_scope(modules, audits):
    prior, odd, final = (exterior(modules[name].read_text()) for name in (PARENT, ODD, FINAL))
    require(odd == [*prior, "¬Removedi"] and final == [*prior, f"¬{ODD}.Removedi", "¬Removedi"],
            "All previous exterior filters are retained")
    final_code = compact(modules[FINAL].read_text())
    odd_code = compact(modules[ODD].read_text())
    require("defOriented(indexjhui:Nat):Prop:=index=aj∧tj+1=2^(h+3)*u∧u%2=1∧3^(h+1)*u=4*i+3"
            in final_code, "Exact H3 orientation")
    require("defz(n:Nat):=6+16*n" in compact(modules["Base0Q12H3_52"].read_text()), "Original Q12 H3 progression")
    require("defLastPhase(i:Nat):Prop:=i%2=0∨i%32=15" in final_code, "Last-phase predicate")
    odd_body = odd_code.split("defPhase(i:Nat):Prop:=", 1)[1].split("theoremphase_iff", 1)[0]
    odd_classes = set(map(int, re.findall(r"i%128=(\d+)", odd_body)))
    require(odd_classes == {17, 45, 49, 81, 103, 109, 113, 127}, "Odd phase set")
    earlier = compact(modules["Base0Q12H3_52"].read_text())
    exact = re.search(r"GoodResidues=\[([\d,]+)\]:=by", earlier)
    require(exact is not None, "Earlier H3 residue certificate")
    first = set(map(int, exact[1].split(",")))
    last = {i for i in range(128) if i % 2 == 0 or i % 32 == 15}
    groups = (first, odd_classes, last)
    require(tuple(map(len, groups)) == (52, 8, 68) and sum(map(len, groups)) == len(set.union(*groups)) == 128,
            "Disjoint local phase coverage")
    require("theoremoutsideQ(rem:Remaining0):OutsideQ" in final_code
            and "theoremtransferRemoved(rem:OutsideQ)" in final_code
            and "exactBase0Q12H3Inputs.wholerementryoddorientation" in final_code, "Final transfer premise")
    inputs = compact(modules["Base0Q12H3Inputs"].read_text())
    require("theoremevenInputs(clean:CleanOdd):Base0Q12H3Edges.EvenInputs" in inputs
            and "theoremwhole(rem:Base0Q12H3Leaves.OutsideQ)" in inputs, "Distinct even and whole premises")
    even = compact(modules["Base0Q12H3EvenComplete"].read_text())
    require("theoremtransferEvenDiv3(clean:CleanOdd)(i:Nat)(even:i%2=0)(tri:i%3=0):Transferi"
            in even, "Even sector is conditional on CleanOdd")
    checks = {
        FINAL: ("convergence_iff_exterior", "outsideQ", "transferRemoved", "phases_exhaustive",
                "phases_disjoint", "removed_union_iff", "disjoint", "fresh", "pending44721"),
        ODD: ("convergence_iff_exterior", "transferRemoved", "disjoint", "fresh", "pending44721"),
        "Base0Q12H3Alt": ("rescue12", "rescue88"),
        "Base0Q12H3Edges": ("edge45", "edge127", "terminal", "fullPhase"),
        "Base0Q12H3Leaves": ("underOutside",),
        "Base0Q12H3EvenComplete": ("transferEvenDiv3",),
        "Base0Q12H3Inputs": ("evenInputs", "whole"),
    }
    for module, theorems in checks.items():
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{theorem}" in report for theorem in theorems), f"Independent audit: {module}")
    print("Exact H3 orientation, 52+8+68 disjoint local phases, guarded premises, and pending44721 checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and rerun the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    assets = base.read_json("receipts.json")
    check_graph(assets, modules)
    check_books(modules, assets)
    check_scope(modules, audits)
    if args.lean:
        base.rebuild(modules, audits)
