"""Integrity, bounded replay and optional independent Lean compilation."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
bounded = root.parent / "COLLATZ_TERRAS92_BOUNDED_20261212"
prior = root.parent / "COLLATZ_FUSIONS_20261212"
parser = argparse.ArgumentParser()
parser.add_argument("--lean", action="store_true", help="build the import closure in a temporary directory")
args = parser.parse_args()
for folder in (root, bounded, prior):
    for line in (folder / "SHA256SUMS").read_text().splitlines():
        sha, filename = line.split("  ", 1)
        p = folder / filename
        if folder not in p.resolve().parents or hashlib.sha256(p.read_bytes()).hexdigest() != sha:
            raise SystemExit(f"Integrity failure {filename}")
names = ["Terras92SmallControl" + suffix for suffix in ("Base", "Certificates", "Closed", "ClosedAudit")]
receipts = json.loads((root / "receipts.json").read_text())
for name in names:
    receipt = receipts[name]
    source = name + ".lean"
    if receipt["status"] != "PASS" or receipt["artifact_sha256"][source] != hashlib.sha256((root / source).read_bytes()).hexdigest():
        raise SystemExit(f"Source mismatch {name}")
    if not receipt["axioms"]:
        raise SystemExit(f"Missing audit {name}")
    for ax in receipt["axioms"]:
        if re.fullmatch(r"'Terras92SmallControl[.a-zA-Z0-9_]+' does not depend on any axioms", ax):
            continue
        found = re.fullmatch(r".+ depends on axioms: \[(.*)\]", ax)
        if not found or set(found[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axiom report {ax}")

blocks = (root / "Terras92SmallControlCertificates.lean").read_text()
intervals = re.findall(r"^theorem (?:block[0-9]+|tail) : checkBlock ([0-9]+) ([0-9]+) = true := by decide$", blocks, re.M)
expected = [(2 + i * 1000, 1000) for i in range(99)] + [(99002, 998)]
if [(int(a), int(b)) for a, b in intervals] != expected:
    raise SystemExit("Incorrect block coverage")
print("Verified 100 contiguous blocks covering [2,100000).")
result = subprocess.check_output([sys.executable, "-I", "-B", str(bounded / "control_135.py")], text=True).strip()
if result != "99998 135 35655 1":
    raise SystemExit("Unexpected small-clock replay")
print(result)

# Reuse the published dependency planner and axioms check without editing the archive.
with tempfile.TemporaryDirectory() as tmp:
    temp = Path(tmp)
    shutil.copytree(prior / "lean", temp / "lean")
    (temp / "audit").mkdir()
    for p in [bounded / "Terras92Bounded2300.lean", *(root / (n + ".lean") for n in names)]:
        name = p.name
        shutil.copyfile(p, temp / ("audit" if name.endswith("Audit.lean") else "lean") / name)
    shutil.copyfile(prior / "verify.py", temp / "verify.py")
    runner = runpy.run_path(str(temp / "verify.py"), run_name="phase_dependencies")
    plan = runner["ordered"]({n for a in runner["audits"] for n in runner["imports"](a)})
    print(f"Import closure: {len(plan)} sources, audits: {len(runner['audits'])}. Integrity and arithmetic OK.")
    if args.lean:
        runner["rebuild"](False)
