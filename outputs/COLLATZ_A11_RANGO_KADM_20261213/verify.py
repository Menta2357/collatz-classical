"""Verify the A11 internal rank and favorable reduction package with Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import subprocess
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
RANK = "A11RankGraph"
FAVORABLE = "A11Favorable"
FINAL = "CollatzResidualBase0Rank0A11Favorable"
PHASE117 = "CollatzResidualBase0Rank0Phase117"
FAVORABLE_RECEIPT = "fcb3b42b0ca0b8f6c9aadc6990da7134ab04c45207b8568bd98498ad3c003b55"
FINAL_RECEIPT = "4eb1af86d45342fd35336acd179ca5ba25d7d33a60a7be8c535594f0eea97173"
RECEIPT = "15f86ccf3af2e116f3f69fb300512ef78e84aa14094bb42d6d64e66a58692e51"
PARENTS = {
    "Base0K63117Neighbors": "f7f2f0f3103e2ad68690a68fc356042a65b92b61996d854b3f7d0bc410cb0683",
    "CollatzResidualBase0Rank0Phase117": "550f4fb77b90594192824a775fffd9bd83768fee354bf1c906f1665a0a7a544d",
}
TEMPLATES = {
    "kEven", "kA", "kOdd", "aA", "aK", "aD", "dD", "dK",
    "dM", "mK2", "mKv1", "mDv3", "mM", "mOddK", "m23", "m71",
}


def check_release(modules, audits):
    receipts = base.read_json("receipts.json")
    require(set(receipts) == {RANK,FAVORABLE,FINAL} and receipts[RANK]["receipt_sha256"] == RECEIPT
            and set(receipts[RANK]["parent_receipts_sha256"]) == set(PARENTS.values()), "Release receipt")
    prior = ROOT.parent / "COLLATZ_BASE0_RANK0_SECTOR54_20261213" / "receipts.json"
    old = json.loads(prior.read_text())
    for name, receipt in PARENTS.items():
        require(old[name]["receipt_sha256"] == receipt, f"Published parent receipt: {name}")
    require(set(base.imports(modules[RANK])) == PARENTS.keys() and len(modules) == 268,
            "The pinned Lean import closure")
    paths = audits[ROOT / f"audit/Audit{RANK}.lean"]
    required = {"oriented_flip", "step_decreases", "walk_bound", "no_long_walk", "no_infinite_walk"}
    require(set(paths) == {f"{RANK}.{name}" for name in required}, "Exact independent audit declarations")


def check_favorable(modules, audits):
    receipts = base.read_json("receipts.json")
    require(receipts[FAVORABLE]["receipt_sha256"] == FAVORABLE_RECEIPT
            and receipts[FINAL]["receipt_sha256"] == FINAL_RECEIPT
            and receipts[FAVORABLE]["parent_receipts_sha256"] == [PARENTS[PHASE117]]
            and set(receipts[FINAL]["parent_receipts_sha256"]) == {PARENTS[PHASE117], FAVORABLE_RECEIPT},
            "Favorable stage and integration receipt graph")
    require(set(base.imports(modules[FAVORABLE])) == {PHASE117, "Base0Direct27"}
            and base.imports(modules[FINAL]) == [FAVORABLE], "Favorable imports")
    source = modules[FAVORABLE].read_text()
    table = source.split("inductive Bank", 1)[1].split("theorem bankPrefix", 1)[0]
    rows = {int(r): (int(s), int(ds)) for r, s, ds in re.findall(
        r"^  \| r(\d+) \(q : Nat\) : Bank \(a \1 q\) \((\d+)\+(\d+)\*q\)$", table, re.M)}
    require(len(rows) == 12, "All 12 exact bank rows")
    pattern = re.compile(
        r'^theorem ([xy])(\d+) \(q : Nat\) :\s+Path \(([XY]) \(a \2 q\)\) '
        r'11 \((.+)\) (\d+) (\d+) "([EO]*)" := by$', re.M
    )
    starts = set()
    for name, residue, arm, target, odds, cost, word in pattern.findall(source):
        r = int(residue)
        require(name.upper() == arm and (arm, r) not in starts and len(word) == 11, "Bank arm and clock")
        s, ds = rows[r]
        expected = f"3*({s}+{ds}*q)+2" if arm == "X" else f"{s}+{ds}*q"
        end = (3*s+2, 3*ds) if arm == "X" else (s, ds)
        require(target == expected, f"Bank terminal at {arm}({r}+2048q)")
        start = base.from_index(arm, (r, 2048))
        base.replay([*start, *end, word, int(odds), int(cost)])
        starts.add((arm, r))
    require(starts == {(arm, r) for arm in "XY" for r in rows}, "All 24 physical prefixes")
    require(rows[1387][0] == 494 and (494+1) % 4 == 3 and rows[973][0] == 1040
            and (1040+1) % 4 == 1, "The two exact controls at q=0")
    src = "".join(source.split())
    require("(entry:s+1=2^h*u)(odd:u%2=1)(phase:(3^h*u)%4=3)" in src
            and "Book(Xa0)(13+h)z(ox+h)(3^h*bx+2048*oddCosth)" in src
            and "Book(Ya0)(13+h)z(oy+h+1)(3^(h+1)*by0+2048*(3*oddCosth+2^(h+1)))" in src,
            "Absolute X/Y clock, odd counts and additive costs")
    final = "".join(modules[FINAL].read_text().split())
    require("defRemoved(i:Nat):Prop:=i%3≠2∧i%27≠9∧∃shu,Bankis∧s+1=2^h*u∧u%2=1∧(3^h*u)%4=3" in final,
            "Exact new exclusion guard")
    prefix = "theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔("
    previous = "".join(modules[PHASE117].read_text().split()).split(prefix, 1)[1].split("):=", 1)[0]
    require(previous.endswith("¬Removedi→Transferi"), "Previous Phase117 guard")
    expected = previous.removesuffix("¬Removedi→Transferi")+f"¬{PHASE117}.Removedi→¬Removedi→Transferi"
    require(prefix+expected+"):=" in final, "All preceding guards are preserved")
    for module, names in (
        (FAVORABLE, ("bankBooks","bankTransfer","negative973")),
        (FINAL, ("convergence_iff_remaining","convergence_iff_exterior","restore","fresh1387","pending973")),
    ):
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{name}" in report for name in names), f"Independent audit: {module}")
    print("Replayed 24 affine bank arms and checked the exact favorable guard, full clocks and both controls.")


def check_scope(path):
    source = path.read_text()
    s = "".join(source.split())
    require("defscore(s:State):Nat:=matchs.kindwith|.Kk=>3*k|.Ax=>x|.Db=>2*b|.Mm=>2*m" in s,
            "Exact four-part score")
    step = source.split("inductive Step", 1)[1].split("private theorem powCompare", 1)[0]
    rows = {name: row for name, row in re.findall(
        r"^  \| (\w+) (.*?)(?=^  \| |\Z)", step, flags=re.M | re.S)}
    require(rows.keys() == TEMPLATES, "Exact internal Step constructor set")
    require({name for name, row in rows.items() if "!rev" in row} == {"dM", "mM"},
            "Only the two return edges flip orientation")
    require("(hlo : 2≤h) (hhi : h≤6)" in rows["dM"] and
            "(elo : 3≤e) (ehi : e≤7)" in rows["mM"], "Return exponent bounds")
    require("theoremstep_decreases{st:State}(edge:Stepst):scoret<scores" in s
            and "theoremwalk_bound{n:Nat}{st:State}(walk:Walknst):scoret+n≤scores" in s
            and "theoremno_long_walk{n:Nat}{st:State}(long:scores<n):¬Walknst" in s
            and "theoremno_infinite_walk:¬∃f:Nat→State,∀n,Step(fn)(f(n+1))" in s,
            "Internal decrease and walk bounds")
    print("All 16 constructors, exact return guards, two orientation flips and internal walk bounds checked.")


def replay():
    got = subprocess.check_output([sys.executable, "-IB", str(ROOT / "checks/check_rows.py")])
    require(got == (ROOT / "checks/controls.txt").read_bytes(), "Bounded replay differs from the audited transcript")
    lines = got.decode().splitlines()
    require(len(lines) == 28 and lines[-2] == "16 templates PASS; bounded exponents checked at every allowed value"
            and lines[-1] == "e=8 STOP outside graph: 275966 294698 551932 589396",
            "Bounded replay and the out-of-graph control")
    print("26 two-arm controls agree with the audit, with the separate e=8 boundary control.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned closure and rerun the independent audit.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    check_release(modules, audits)
    check_scope(modules[RANK])
    check_favorable(modules, audits)
    replay()
    if args.lean:
        base.rebuild(modules, audits)
