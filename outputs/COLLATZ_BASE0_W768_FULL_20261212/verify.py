"""Integrity, affine replay and optional independent Lean compilation."""
import argparse
import hashlib
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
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
for folder in (root, t68, t56, t50, t29, t14, t11, t8, t5, tern, w768, whole, domain, hist, phases, prior):
    for line in (folder / "SHA256SUMS").read_text().splitlines():
        sha, filename = line.split("  ", 1)
        p = folder / filename
        if folder not in p.resolve().parents or hashlib.sha256(p.read_bytes()).hexdigest() != sha:
            raise SystemExit(f"Integrity failure {filename}")
for package in (hist, whole, w768, tern, t5, t8, t11, t14, t29, t50, t56, t68, root):
    subprocess.run([sys.executable, "-I", "-B", str(package / "check.py")], cwd=package, check=True)

# Constant identities behind the residue map and its inverse.
if (63484 + 73728*620, 73728*1024) != (45774844, 75497472):
    raise SystemExit("Incorrect residue map")
if 803*2187 != 1715*1024 + 1 or 803*1884+620 != 1478*1024:
    raise SystemExit("Incorrect inverse modulo 1024")
if 1884+2187*620 != 1326*1024 or (1884+2187*108) % 1024 != 512:
    raise SystemExit("Incorrect order boundary")

# Reuse the published dependency planner and axioms check without editing the archive.
with tempfile.TemporaryDirectory() as tmp:
    temp = Path(tmp)
    shutil.copytree(prior / "lean", temp / "lean")
    (temp / "audit").mkdir()
    for p in [*phases.glob("*.lean"), *(phases / "sisters").glob("*.lean"), *hist.glob("*.lean"), *domain.glob("*.lean"), *whole.glob("*.lean"), *w768.glob("*.lean"), *tern.glob("*.lean"), *t5.glob("*.lean"), *t8.glob("*.lean"), *t11.glob("*.lean"), *t14.glob("*.lean"), *t29.glob("*.lean"), *t50.glob("*.lean"), *t56.glob("*.lean"), *t68.glob("*.lean"), *root.glob("*.lean")]:
        if p.name.startswith("Audit") and p.parent != root:
            continue
        name = p.name
        shutil.copyfile(p, temp / ("audit" if name.startswith("Audit") else "lean") / name)
    shutil.copyfile(prior / "verify.py", temp / "verify.py")
    runner = runpy.run_path(str(temp / "verify.py"), run_name="phase_dependencies")
    plan = runner["ordered"]({n for a in runner["audits"] for n in runner["imports"](a)})
    print(f"Import closure: {len(plan)} sources, audits: {len(runner['audits'])}. Integrity and arithmetic OK.")
    if args.lean:
        runner["rebuild"](False)
