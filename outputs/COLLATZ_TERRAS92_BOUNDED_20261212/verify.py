"""Integrity, bounded replay and optional independent Lean compilation."""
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
import json

receipts = json.loads((root / "receipts.json").read_text())
for name in ("Terras92Bounded2300", "AuditTerras92Bounded2300"):
    receipt = receipts[name]
    source = name + ".lean"
    if receipt["status"] != "PASS" or receipt["artifact_sha256"][source] != hashlib.sha256((root / source).read_bytes()).hexdigest():
        raise SystemExit(f"Source mismatch {name}")
for script in ("terras92_bounded2300_verify.py", "control_135.py"):
    result = subprocess.check_output([sys.executable, "-I", "-B", str(root / script)], text=True).strip()
    if script == "control_135.py" and result != "99998 135 35655 1":
        raise SystemExit("Unexpected small-clock replay")
    print(result)

# Reuse the published dependency planner and axioms check without editing the archive.
with tempfile.TemporaryDirectory() as tmp:
    temp = Path(tmp)
    shutil.copytree(prior / "lean", temp / "lean")
    (temp / "audit").mkdir()
    for p in root.glob("*.lean"):
        name = p.name
        shutil.copyfile(p, temp / ("audit" if name.startswith("Audit") else "lean") / name)
    shutil.copyfile(prior / "verify.py", temp / "verify.py")
    runner = runpy.run_path(str(temp / "verify.py"), run_name="phase_dependencies")
    plan = runner["ordered"]({n for a in runner["audits"] for n in runner["imports"](a)})
    print(f"Import closure: {len(plan)} sources, audits: {len(runner['audits'])}. Integrity and arithmetic OK.")
    if args.lean:
        runner["rebuild"](False)
