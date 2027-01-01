"""Verify the uniform Q12 release with Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from math import gcd
from pathlib import Path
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
PARENT = "CollatzResidualBase0Rank0Q12H3Complete"
FINAL = "CollatzResidualBase0Rank0Q12Uniforme"
UNIFORM = "Base0Q12Uniforme49"
FUSION = "Base0Q12H2Fusion"
PREFIX = "Base0Q12H2Prefix"
PRIOR_RECEIPT = "bcbfaf39c8887dea588fe728a2fe78c5a4a257ab21fe2e30814656ba964a3fb1"
FINAL_RECEIPT = "6b5858bdf72355eba736ef6c668b02629ce2b68de2edd76a2ba89079f8d60b9b"

AFFINE = re.compile(r"^def (\w+) \((\w+) : Nat\)(?: : Nat)? := (\d+)\s*\+\s*(\d+)\s*\*\s*\2$", re.M)
PATH = re.compile(
    r'^(?:private )?theorem (\w+) \((\w+) : Nat\) :\s+Path (.+?) '
    r'(\d+) (.+?) (\d+) (\d+)\s+"([EO]*)" := by$', re.M
)
BOOK_COUNTS = {
    PREFIX: 8, FUSION: 4, "Base0Q12H2Two": 6, "Base0Q12H1Exterior": 8, UNIFORM: 8,
}


def compact(text):
    return "".join(text.split())


def definitions(source):
    return {name: (int(start), int(slope)) for name, _, start, slope in AFFINE.findall(source)}


def point(expr, var, defs):
    expr = expr.strip()
    if expr.startswith("(") and expr.endswith(")"):
        expr = expr[1:-1]
    arm = re.fullmatch(r"([XY]) (.+)", expr)
    if arm:
        return base.from_index(arm[1], point(arm[2], var, defs))
    constant = slope = 0
    for term in compact(expr).split("+"):
        if term.isdecimal():
            constant += int(term)
            continue
        match = re.fullmatch(r"(?:([0-9]+)\*)?([a-zA-Z0-9_]+)", term)
        require(match is not None, f"Unsupported physical affine term: {term}")
        scale = int(match[1] or "1")
        name = match[2]
        require(name == var or (name.endswith(var) and name[:-len(var)] in defs), f"Unknown affine term: {term}")
        a, da = (0, 1) if name == var else defs[name[:-len(var)]]
        constant += scale*a
        slope += scale*da
    return constant, slope


def check_books(modules):
    result = {}
    for module, count in BOOK_COUNTS.items():
        source = modules[module].read_text()
        defs = definitions(source)
        paths = PATH.findall(source)
        require(len(paths) == count, f"Complete fixed Path set: {module}")
        books = {}
        for name, var, origin, clock, terminal, odds, cost, word in paths:
            require(int(clock) == len(word) and name not in books, f"Clock or duplicate: {module}.{name}")
            row = (*point(origin, var, defs), *point(terminal, var, defs), word, int(odds), int(cost))
            base.replay(row)
            books[name] = row
        result[module] = books
    print("Replayed all 34 affine Path declarations, including the eight uniform paths.")
    return result


def check_uniform(modules, books):
    source = modules[UNIFORM].read_text()
    defs = definitions(source)
    prior = modules["Base0Corte58Q12"].read_text()
    a = definitions(prior)["aQ"]
    require(defs["a"] == a == (44721, 93386641873154605056), "Original Q12 progression")
    meetings = (("Xa", "Xb", 14, 18), ("Yb", "Xc", 58, 12),
                ("Yc", "Xu", 18, 14), ("Yu", "Ya", 3, 49))
    for k, (left, right, clock_left, clock_right) in enumerate(meetings):
        x, y = (books["path_"+arm] for arm in (left, right))
        require((len(x[4]), len(y[4])) == (clock_left, clock_right)
                and x[2:4] == y[2:4] == defs[f"e{k}"], f"Uniform meeting {k}")
        for arm, row in ((left, x), (right, y)):
            require(row[:2] == base.from_index(arm[0], defs[arm[1]]), f"Uniform original or source: {arm}")
    prior_prefix = {name: word for name, _, _, _, _, _, _, word in PATH.findall(prior)
                    if name in ("qPrefixX", "qPrefixY")}
    require(prior_prefix["qPrefixX"].startswith(books["path_Xa"][4])
            and prior_prefix["qPrefixY"].startswith(books["path_Ya"][4]), "Original X and Y histories")
    require(books["path_Ya"][-2:] == (34, 62767726945796041)
            and defs["e3"] == (35771462, 74696696580445770553344), "Final absolute Y ledger")
    for name in ("b", "c", "u"):
        a0, da = defs[name]
        require(a[0]%32 == 17 and a[1]%32 == 0 and a0%32 != 17 and da%32 == 0
                and a0%2 == 1 and (a0+1)%3 != 0 and da%3 == 0
                and (a0+1)%8192 != 0 and da%8192 == 0 and a0%32 != 15
                and (a0-45)%gcd(196608, da) != 0, f"Outside-Q12 CleanOdd source: {name}")
    code = compact(source)
    require("theoremtransferFamily(rem:OutsideQ)(n:Nat):Transfer(aQn)" in code
            and "haveclean:=Base0Q12H3Leaves.underOutsiderem" in code
            and "exactmeet(path_Yun)(path_Yan)hu" in code, "Uniform transfer premise and direction")
    print("Uniform clocks 14/18, 58/12, 18/14 and 3/49, both original histories, and outside sources checked.")


def check_graph(assets, modules):
    releases = {receipt["receipt_sha256"]: (name, receipt) for name, receipt in assets.items()}
    require(len(releases) == len(assets) == 7 and releases[FINAL_RECEIPT][0] == FINAL,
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
    require(reachable_sources == modules.keys() and len(reachable_sources) == 255, "Exact final source closure")
    aux = assets[FUSION]["audited_prefix"]
    require(aux["module"] == PREFIX and modules[PREFIX] == ROOT/aux["source"]
            and any(name.startswith(PREFIX+".") for name in assets[FUSION]["axioms"]),
            "Transitive independent audit of the H2 prefix")
    prior = ROOT.parent / "COLLATZ_BASE0_RANK0_Q12_H3_ORIENTED_20261213" / "receipts.json"
    old = json.loads(prior.read_text())[PARENT]
    require(old["receipt_sha256"] == PRIOR_RECEIPT, "Previously published parent receipt")


def check_scope(modules, audits):
    final = compact(modules[FINAL].read_text())
    leaves = compact(modules["Base0Q12H3Leaves"].read_text())
    outside = leaves.split("defOutsideQ:Prop:=", 1)[1].split("defCleanOdd", 1)[0]
    prefix = "theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔("
    require(prefix+outside+"):=" in final, "Literal OutsideQ exterior")
    require("defRemaining0:Prop:=Base0Q12H3Leaves.OutsideQ" in final
            and "defRemoved(i:Nat):Prop:=∃z,i=aQz" in final, "All Q12 removed under OutsideQ")
    require("by_caseshit:Removedi" in final and "exactBase0Q12Uniforme49.transferFamilyremz" in final
            and "no58noQ12noPriornoH4noH3(funzeq=>hit⟨z,eq⟩)" in final,
            "Restore with the exact outside premise in both cases")
    for branch, mod, residue in (("2", 8, 2), ("1", 4, 0)):
        stage = f"CollatzResidualBase0Rank0Q12H{branch}Complete"
        source = compact(modules[stage].read_text())
        require(f"theoremremoved_iff(w:Nat):Removed(aQw)↔w%{mod}={residue}" in source,
                f"H{branch} stage guard")
    checks = {
        UNIFORM: ("path_Xa", "path_Ya", "pay_b", "pay_c", "pay_u", "transferFamily"),
        FUSION: ("directBooks", "auxBooks", "transferFamily"),
        "Base0Q12H2Two": ("gEnd", "aEnd", "signedBooks", "transferFamily"),
        FINAL: ("convergence_iff_exterior", "convergence_iff_remaining", "restore",
                "transferFamily", "removed44721", "removedZ1", "pending9"),
    }
    for module, theorems in checks.items():
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{theorem}" in report for theorem in theorems), f"Independent audit: {module}")
    print("H2 and H1 guards, all Q12 excluded by the uniform route, and the audited pending9 checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and rerun the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    check_graph(base.read_json("receipts.json"), modules)
    books = check_books(modules)
    check_uniform(modules, books[UNIFORM])
    check_scope(modules, audits)
    if args.lean:
        base.rebuild(modules, audits)
