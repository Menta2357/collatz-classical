"""Check the transport manifest and the active row 232 import delta."""
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def imports(path):
    for line in re.findall(r'^import[ \t]+([^\n]+)', path.read_text(), re.M):
        yield from line.partition('--')[0].split()


manifest = dict(line.split(maxsplit=1)[::-1]
                for line in (root / 'SHA256SUMS').read_text().splitlines())
actual = {f.relative_to(root).as_posix() for f in root.rglob('*')
          if f.is_file() and f.name != 'SHA256SUMS'}
assert manifest.keys() == actual
for name, pin in manifest.items():
    assert digest(root / name) == pin, name
receipt = read(root / 'receipts.json')
delta = read(root / 'delta.json')
assert digest(root / 'receipts.json') == delta['active_receipt'] == (
    'c2f7d7542a92e8e362e318005df9ddff8225fb3babbe8026d16b8aaed1f4d0b9')
assert receipt['independent_reimport'] == 'PASS' and receipt['rank'] == 523
base = read(root.parent / 'COLLATZ_P53_JOB102/dependencies.json')
job103 = read(root.parent / 'COLLATZ_P53_JOB103/receipts.json')
previous = read(root.parent / 'COLLATZ_P53_JOB104_JOB105/receipts.json')
job106 = read(root.parent / 'COLLATZ_P53_JOB106/delta.json')
r370 = read(root.parent / 'COLLATZ_P53_R370_Y58/delta.json')
assert r370['active_receipt'] == receipt['parent_receipt_sha256']
assert receipt['delta'] == {'intercept': 1131099875562376657917, 'stride': 1891079497931380752384, 'parameter': 'Nat'}
known = {row['module'] for row in base['sources']} | set(base['external'])
known.update(job103['checks']['new_modules'])
for stage in previous['deltas']:
    known.update(stage['checks']['new_modules'])
known.update(job106['new_modules'])
known.update(r370['new_modules'])
modules = delta['new_modules']
pending, visited = ['R370Y58232Active'], set()
while pending:
    name = pending.pop()
    if name in known or name in visited:
        continue
    path = root / 'lean' / (name + '.lean')
    assert digest(path) == modules[name]['source_sha256']
    visited.add(name)
    pending.extend(imports(path))
assert visited == modules.keys() and len(visited) == 6
assert visited == {f.stem for f in (root / 'lean').glob('*.lean')}
assert digest(root / 'Audit.lean') == receipt['sha256']['Audit.lean']
assert set(imports(root / 'Audit.lean')) <= known | visited
print('PASS: six Lean modules, closed against the active R370 Y58 cut.')
