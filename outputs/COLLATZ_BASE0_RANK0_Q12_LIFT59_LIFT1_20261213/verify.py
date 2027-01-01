"""Verify the LIFT59 and LIFT1 release with Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
PARENT = "CollatzResidualBase0Rank0Q12Uniforme"
MID = "CollatzResidualBase0Rank0Q12Lift59"
FINAL = "CollatzResidualBase0Rank0Q12Lift1"
DIRECT59, DIRECT1 = "Base0Lift59Direct", "Base0Lift1Direct"
PATHS59, PATHS1 = "Base0Lift59Paths", "Base0Lift1Paths"
PRIOR_RECEIPT = "6b5858bdf72355eba736ef6c668b02629ce2b68de2edd76a2ba89079f8d60b9b"
FINAL_RECEIPT = "ce3124914fcd48b83102825b774598257bb7d9168810f41821e2c9da14eecd23"

parent_package = ROOT.parent / "COLLATZ_BASE0_RANK0_Q12_UNIFORME49_20261213"
verifier = parent_package / "verify.py"
if sha256(verifier.read_bytes()).hexdigest() != "b38d8094e9e8058a3afafecddd0aac12226e6647d72bb2363b5cd83f91f8795c":
    raise SystemExit("Unexpected version of the uniform Q12 verifier.")
spec = spec_from_file_location("uniform_verifier", verifier)
uniform = module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(uniform)
base = uniform.base
base.ROOT = ROOT
require = base.require
compact = uniform.compact


def load_books(path):
    source = path.read_text()
    defs = uniform.definitions(source)
    books = {}
    for name, var, origin, clock, terminal, odds, cost, word in uniform.PATH.findall(source):
        require(int(clock) == len(word) and name not in books, f"Clock or duplicate: {path.name}.{name}")
        row = (*uniform.point(origin, var, defs), *uniform.point(terminal, var, defs),
               word, int(odds), int(cost))
        base.replay(row)
        books[name] = row
    require(len(books) == 8, f"Exact books: {path.name}")
    return books, defs


def check_meetings(books, defs, pairs):
    for (left, larm, li, lclock), (right, rarm, ri, rclock) in pairs:
        x, y = books[left], books[right]
        require(x[:2] == base.from_index(larm, defs[li]) and y[:2] == base.from_index(rarm, defs[ri])
                and (len(x[4]), len(y[4])) == (lclock, rclock)
                and x[2:4] == y[2:4], f"Both coefficients and physical clocks: {left} / {right}")


def check_paths(modules):
    even, even_defs = load_books(modules["Base0Q12Uniforme49"])
    odd, odd_defs = load_books(modules[PATHS59])
    one, one_defs = load_books(modules[PATHS1])
    check_meetings(even, even_defs, [
        (("path_Xa", "X", "a", 14), ("path_Xb", "X", "b", 18)),
        (("path_Yb", "Y", "b", 58), ("path_Xc", "X", "c", 12)),
        (("path_Yc", "Y", "c", 18), ("path_Xu", "X", "u", 14)),
        (("path_Yu", "Y", "u", 3), ("path_Ya", "Y", "a", 49)),
    ])
    check_meetings(odd, odd_defs, [
        (("ax", "X", "a", 14), ("bx", "X", "b", 18)),
        (("byPath", "Y", "b", 58), ("rx", "X", "r", 20)),
        (("ry", "Y", "r", 20), ("ux", "X", "u", 8)),
        (("uy", "Y", "u", 0), ("ay", "Y", "a", 46)),
    ])
    check_meetings(one, one_defs, [
        (("ax", "X", "a", 1), ("bx", "X", "b", 9)),
        (("byPath", "Y", "b", 8), ("cx", "X", "c", 11)),
        (("cy", "Y", "c", 0), ("ux", "X", "u", 3)),
        (("uy", "Y", "u", 15), ("ay", "Y", "a", 1)),
    ])
    require(even_defs["a"] == (44721, 81*2**60) and odd_defs["a"] == (44721+81*2**59, 81*2**60),
            "LIFT59 even and odd original indices")
    require(odd["ax"][4] == even["path_Xa"][4] and even["path_Ya"][4].startswith(odd["ay"][4])
            and odd["ay"][-2:] == (31, 2275211881719275), "LIFT59 original histories and Y cost")
    require(one_defs["a"] == (9, 162) and one["ay"][-2:] == (1, 1)
            and one["ay"][2:4] == (395, 6561), "LIFT1 original Y ledger")
    for name, phase in zip(("b", "c", "u"), (21, 99, 29)):
        i, slope = one_defs[name]
        require(slope % 384 == 0 and i % 3 == 1 and i % 128 == phase, f"LIFT1 source phase {name}")
        require(i % 4 == 3 or (81*(i//4)+25) % 32 != 0, f"LIFT1 neighbor exclusion {name}")
    require(44721 == 9+162*276 and 81*2**59 == 162*2**58 and 63 % 81 != 9,
            "Exponent reduction and boundary arithmetic")
    print("Replayed eight affine ledgers in each of the two new routes and eight inherited even-p ledgers.")


def check_graph(assets, modules):
    prior = json.loads((parent_package/"receipts.json").read_text())[PARENT]
    require(prior["receipt_sha256"] == PRIOR_RECEIPT and assets[FINAL]["receipt_sha256"] == FINAL_RECEIPT,
            "Release endpoints")
    require(set(assets) == {DIRECT59, DIRECT1, MID, FINAL} and len(modules) == 261, "Release source closure")
    d59, m, d1 = (assets[name]["receipt_sha256"] for name in (DIRECT59, MID, DIRECT1))
    parents = {DIRECT59: {PRIOR_RECEIPT}, MID: {PRIOR_RECEIPT, d59},
               DIRECT1: {d59}, FINAL: {m, d1}}
    for name, expected in parents.items():
        require(set(assets[name]["parent_receipts_sha256"]) == expected, f"Receipt parents: {name}")
    for direct, paths in ((DIRECT59, PATHS59), (DIRECT1, PATHS1)):
        aux = assets[direct]["audited_paths"]
        require(aux["module"] == paths and modules[paths] == ROOT/aux["source"]
                and any(name.startswith(paths+".") for name in assets[direct]["axioms"]),
                f"Transitive independent audit: {paths}")


def check_scope(modules, audits):
    prior = compact(modules["Base0Q12H3Leaves"].read_text()).split("defOutsideQ:Prop:=", 1)[1].split("defCleanOdd", 1)[0]
    direct59, direct1, mid, final = (compact(modules[name].read_text()) for name in (DIRECT59, DIRECT1, MID, FINAL))
    outside_q, outside_59, outside_1 = "(∀z,i≠aQz)", "(∀p,i≠a59p)", "(∀n,i≠a1n)"
    qualified_59 = "(∀p,i≠Base0Lift59Direct.a59p)"
    require(outside_q in prior, "Original OutsideQ support")
    expected59 = prior.replace(outside_q, outside_59)
    expected1 = prior.replace(outside_q, qualified_59+"→"+outside_1)
    exterior = "theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔("
    require("defExterior59:Prop:="+expected59 in direct59 and exterior+expected59+"):=" in mid,
            "Literal LIFT59 exterior")
    require("defExterior1:Prop:="+expected1 in direct1 and exterior+expected1+"):=" in final
            and "defRemaining0:Prop:=Base0Lift1Direct.Exterior1" in final, "Literal LIFT1 exterior")
    require("theoremsupport_iff(i:Nat):Removed1i↔i%2=1∧i%81=9" in final
            and "theoremtransferPower(rem:Exterior1)(kp:Nat)(positive:1≤k):Transfer(44721+81*2^k*p)" in direct1
            and "theoremtransferBoundary(rem:Exterior1)(p:Nat)(even:p%2=0):Transfer(44721+81*p)" in direct1,
            "LIFT1 support and exponent signatures")
    require("theoremtransferFamily(rem:Exterior1)(n:Nat):Transfer(a1n)" in direct1
            and "theoremtransferFamily(rem:Exterior59)(p:Nat):Transfer(a59p)" in direct59,
            "Each transfer uses the reduced exterior")
    checks = {
        DIRECT59: ("transferFamily", "transferEven", "transferOdd"),
        MID: ("convergence_iff_exterior", "freshOne", "pending9"),
        DIRECT1: ("transferFamily", "transferPower", "transferBoundary"),
        FINAL: ("convergence_iff_exterior", "support_iff", "restore", "fresh9", "pending63"),
    }
    for module, theorems in checks.items():
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{theorem}" in report for theorem in theorems), f"Independent audit: {module}")
    print("Both literal exterior signatures, exact LIFT1 support, exponent guards, and pending63 checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and rerun the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    check_graph(base.read_json("receipts.json"), modules)
    check_paths(modules)
    check_scope(modules, audits)
    if args.lean:
        base.rebuild(modules, audits)
