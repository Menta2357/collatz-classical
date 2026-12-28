"""Check the transport manifest and the exact JOB106 import delta."""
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
    'f3299fa7bda921dbe19d91a8bb50f53a1ae40c6d7a4bf0f31927aca9b4490a8d')
assert receipt['independent_reimport'] == 'PASS' and receipt['rank'] == 523
base = read(root.parent / 'COLLATZ_P53_JOB102/dependencies.json')
job103 = read(root.parent / 'COLLATZ_P53_JOB103/receipts.json')
previous = read(root.parent / 'COLLATZ_P53_JOB104_JOB105/receipts.json')
assert previous['deltas'][-1]['active']['receipt_sha256'] == delta['parent_receipt'] == (
    receipt['parent_receipt_sha256'])
known = {row['module'] for row in base['sources']} | set(base['external'])
known.update(job103['checks']['new_modules'])
for stage in previous['deltas']:
    known.update(stage['checks']['new_modules'])
modules = delta['new_modules']
pending, visited = [receipt['entrypoint'].split('.')[0]], set()
while pending:
    name = pending.pop()
    if name in known or name in visited:
        continue
    path = root / 'lean' / (name + '.lean')
    assert digest(path) == modules[name][path.name]
    visited.add(name)
    pending.extend(imports(path))
assert visited == modules.keys() and len(visited) == 4
assert visited == {f.stem for f in (root / 'lean').glob('*.lean')}
assert digest(root / 'Audit.lean') == receipt['sha256']['Audit.lean']
assert set(imports(root / 'Audit.lean')) <= known | visited
print('PASS: four new Lean modules, closed against JOB105.')
