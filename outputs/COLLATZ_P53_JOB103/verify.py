"""Verify the transport manifest and JOB103 import delta."""
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


manifest = dict(line.split(maxsplit=1)[::-1]
                for line in (root / 'SHA256SUMS').read_text().splitlines())
actual = {f.relative_to(root).as_posix() for f in root.rglob('*')
          if f.is_file() and f.name != 'SHA256SUMS'}
assert manifest.keys() == actual
for name, pin in manifest.items():
    assert digest(root / name) == pin, name
receipt = json.loads((root / 'receipts.json').read_text())
assert receipt['active_chain']['job103']['receipt_sha256'] == (
    '49ee4225be762db5a8a944251f425e1098dc0c9b770fb9de46164b39726f9fd4')
assert receipt['active_chain']['parent']['receipt_sha256'] == (
    'ac1ce0278c3053e20dea59cf7735130d459ca8e8e8c3d4048d76c7df031530cf')
base = json.loads((root.parent / 'COLLATZ_P53_JOB102/dependencies.json').read_text())
old = {row['module'] for row in base['sources']} | set(base['external'])
files = {p.stem: p for p in (root / 'lean').glob('*.lean')}
assert files.keys() == set(receipt['checks']['new_modules']) and len(files) == 4
visited = set()
pending = ['Job103Phase1021Gap15Delta']
while pending:
    name = pending.pop()
    if name in old or name in visited:
        continue
    path = files[name]
    assert digest(path) == receipt['checks']['job103_closure_artifacts'][path.name]
    visited.add(name)
    for line in re.findall(r'^import[ \t]+([^\n]+)', path.read_text(), re.M):
        pending.extend(line.partition('--')[0].split())
assert visited == files.keys()
assert receipt['recorded_reimport'] == 'PASS' and receipt['rank'] == 523
print('PASS: four new Lean modules, closed against JOB102.')
