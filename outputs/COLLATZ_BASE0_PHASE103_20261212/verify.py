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
prior = root.parent / "COLLATZ_FUSIONS_20261212"
parser = argparse.ArgumentParser()
parser.add_argument("--lean", action="store_true", help="build the import closure in a temporary directory")
args = parser.parse_args()
for folder in (root, prior):
    for line in (folder / "SHA256SUMS").read_text().splitlines():
        sha, filename = line.split("  ", 1)
        p = folder / filename
        if folder not in p.resolve().parents or hashlib.sha256(p.read_bytes()).hexdigest() != sha:
            raise SystemExit(f"Integrity failure {filename}")
for f in ("verificar.py", "check_phase.py", "sisters/verificar.py"):
    subprocess.run([sys.executable, "-I", "-B", str(root / f)], cwd=root, check=True)

# Reuse the published dependency planner and axioms check without editing the archive.
with tempfile.TemporaryDirectory() as tmp:
    temp = Path(tmp)
    shutil.copytree(prior / "lean", temp / "lean")
    (temp / "audit").mkdir()
    for p in [*root.glob("*.lean"), *(root/"sisters").glob("*.lean")]:
        name = "AuditSisters.lean" if p.name == "Audit.lean" and p.parent.name == "sisters" else p.name
        shutil.copyfile(p, temp / ("audit" if name.startswith("Audit") else "lean") / name)
    shutil.copyfile(prior / "verify.py", temp / "verify.py")
    runner = runpy.run_path(str(temp / "verify.py"), run_name="phase_dependencies")
    plan = runner["ordered"]({n for a in runner["audits"] for n in runner["imports"](a)})
    print(f"Import closure: {len(plan)} sources, {len(runner['audits'])} audits. Integrity and arithmetic OK.")
    if args.lean:
        runner["rebuild"](False)
