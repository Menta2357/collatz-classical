"""Integrity, affine replay and optional independent Lean compilation."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
rank = root.parent / "COLLATZ_BASE65_RANK_ONE_20261212"
s4 = root.parent / "COLLATZ_BASE65_VECINOS_S4_20261212"
previous = root.parent / "COLLATZ_BASE65_956_20261212"
k2 = root.parent / "COLLATZ_K2_EARLY_20261212"
full = root.parent / "COLLATZ_BASE0_W768_FULL_20261212"
t68 = root.parent / "COLLATZ_BASE0_T68_20261212"
t56 = root.parent / "COLLATZ_BASE0_T56_20261212"
t50 = root.parent / "COLLATZ_BASE0_T50_20261212"
t29 = root.parent / "COLLATZ_BASE0_T29_20261212"
t14 = root.parent / "COLLATZ_BASE0_T14_20261212"
t11 = root.parent / "COLLATZ_BASE0_T11_20261212"
t8 = root.parent / "COLLATZ_BASE0_T8_20261212"
t5 = root.parent / "COLLATZ_BASE0_T5_20261212"
tern = root.parent / "COLLATZ_BASE0_TERNARY81_20261212"
w768 = root.parent / "COLLATZ_BASE0_W768_20261212"
whole = root.parent / "COLLATZ_BASE0_WHOLE_W_20261212"
domain = root.parent / "COLLATZ_BASE0_DOMAIN620_20261212"
hist = root.parent / "COLLATZ_BASE0_HISTORICAL620_20261212"
phases = root.parent / "COLLATZ_BASE0_PHASE103_20261212"
prior = root.parent / "COLLATZ_FUSIONS_20261212"
parser = argparse.ArgumentParser()
parser.add_argument("--lean", action="store_true", help="build the import closure in a temporary directory")
args = parser.parse_args()
for folder in (root, rank, s4, previous, k2, full, t68, t56, t50, t29, t14, t11, t8, t5, tern, w768, whole, domain, hist, phases, prior):
    for line in (folder / "SHA256SUMS").read_text().splitlines():
        sha, filename = line.split("  ", 1)
        p = folder / filename
        if folder not in p.resolve().parents or hashlib.sha256(p.read_bytes()).hexdigest() != sha:
            raise SystemExit(f"Integrity failure {filename}")
receipts = json.loads((root / "receipts.json").read_text())
for item in receipts.values():
    for name, sha in item["sha256"].items():
        if not name.endswith(".olean") and hashlib.sha256((root / name).read_bytes()).hexdigest() != sha:
            raise SystemExit(f"Receipt mismatch {name}")
for name,data in receipts.items():
    if data["status"] != "PASS_LEAN_AND_SEPARATE_IMPORT":
        raise SystemExit(name)
    if not data["axioms"] or any(set(xs) - {"propext","Classical.choice","Quot.sound"}
                                 for xs in data["axioms"].values()):
        raise SystemExit(f"Unexpected dependencies for {name}")
    log = (root / f"Audit{name}.txt").read_text()
    for thm, axioms in data["axioms"].items():
        if f"'{thm}' depends on axioms: [{', '.join(axioms)}]" not in log:
            raise SystemExit(f"Audit mismatch {thm}")
if sum(len(d["axioms"]) for d in receipts.values()) != 29:
    raise SystemExit("Incomplete audits")
replayed = subprocess.check_output([sys.executable, "-IB", str(root / "CollatzBase65Selector_20261212.py")], cwd=root)
if replayed != (root / "REPLAY.log").read_bytes():
    raise SystemExit("Unexpected replay")
subprocess.run([sys.executable, "-IB", str(root / "audit_books.py")], cwd=root, check=True)
from runpy import run_path
check = run_path(str(root / "audit_selector.py"))
# The earlier 63 mod 64 construction uses different sources. The middle pair is identical.
for x, dx, word, y, dy in [(191,192,"O",287,288),(1148,1152,"EE",287,288),
                            (93008,93312,"EEEEOEE",2180,2187),(1721,1728,"OEOOEO",2180,2187)]:
    check["require"](check["image"](x,dx,word)==(y,dy), word)
check["require"]((27*382+20,27*384)==(3*3444+2,3*3456)==(10334,10368), "middle pair")

# Reuse the published dependency planner and axioms check without editing the archive.
with tempfile.TemporaryDirectory() as tmp:
    temp = Path(tmp)
    shutil.copytree(prior / "lean", temp / "lean")
    (temp / "audit").mkdir()
    for p in [*phases.glob("*.lean"), *(phases / "sisters").glob("*.lean"), *hist.glob("*.lean"), *domain.glob("*.lean"), *whole.glob("*.lean"), *w768.glob("*.lean"), *tern.glob("*.lean"), *t5.glob("*.lean"), *t8.glob("*.lean"), *t11.glob("*.lean"), *t14.glob("*.lean"), *t29.glob("*.lean"), *t50.glob("*.lean"), *t56.glob("*.lean"), *t68.glob("*.lean"), *full.glob("*.lean"), *k2.glob("*.lean"), *previous.glob("*.lean"), *s4.glob("*.lean"), *rank.glob("*.lean"), *root.glob("*.lean")]:
        if p.name.startswith("Audit") and p.parent != root:
            continue
        name = p.name
        shutil.copyfile(p, temp / ("audit" if name.startswith("Audit") else "lean") / name)
    shutil.copyfile(prior / "verify.py", temp / "verify.py")
    runner = runpy.run_path(str(temp / "verify.py"), run_name="phase_dependencies")
    plan = runner["ordered"]({n for a in runner["audits"] for n in runner["imports"](a)})
    if len(runner["audits"]) != 6 or not set(receipts) <= plan.keys():
        raise SystemExit("Missing audit or theorem")
    parents = sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
                     for n, p in plan.items() if n != "CollatzResidualBase65Selector")
    encoded = "".join(f"{d}  {n}\n" for n, d in parents).encode()
    if len(parents) != 152 or encoded != (root / "parents.sha256").read_bytes():
        raise SystemExit("Parent sources differ from the audited build")
    print(f"Import closure: {len(plan)} sources, audits: {len(runner['audits'])}. Integrity and arithmetic OK.")
    if args.lean:
        runner["rebuild"](False)
