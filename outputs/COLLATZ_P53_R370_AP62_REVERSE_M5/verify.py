from pathlib import Path
import hashlib
import json
import re

package = Path(__file__).resolve().parent
repo = package.parents[1]
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
for row in (package / "SHA256SUMS").read_text().splitlines():
    pin, name = row.split(maxsplit=1)
    assert digest(package / name) == pin, name
delta = json.loads((package / "delta.json").read_text())
receipts = json.loads((package / "receipts.json").read_text())
prior = delta["base"]
for receipt in receipts["active"]:
    assert receipt["parent"] == prior and receipt["rank"] == 523
    prior = receipt["receipt_sha256"]
assert len(receipts["active"]) == 2 and prior == delta["cut"]
for label, receipt in zip(("AP62", "ReverseM5"), receipts["reconstruction"], strict=True):
    assert receipt["independent_reimport"] == "PASS"
    assert digest(package / "audit" / f"{label}.log") == receipt["artifacts"]["AUDIT.log"]
    assert all(set(a) <= {"propext", "Quot.sound", "Classical.choice"} for a in receipt["axioms"].values())
for module, dependency in delta["dependencies"].items():
    assert digest(repo / dependency["path"]) == dependency["sha256"], module
for module, pin in delta["modules"].items():
    source = package / "lean" / (module + ".lean")
    assert digest(source) == pin, module
    for line in re.findall(r"^import[ \t]+([^\n]+)", source.read_text(), re.M):
        for name in line.partition("--")[0].split():
            assert name in delta["modules"] or name in delta["dependencies"] or name.split(".")[0] in ("Init", "Std", "Lean"), name
print("PASS", len(delta["modules"]), "Lean modules, two active receipts")
