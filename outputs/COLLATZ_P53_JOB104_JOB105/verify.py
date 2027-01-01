"""Check the transport manifest and the JOB104–JOB105 import delta."""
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
assert receipt['status'] == 'PASS'
base = read(root.parent / 'COLLATZ_P53_JOB102/dependencies.json')
previous = read(root.parent / 'COLLATZ_P53_JOB103/receipts.json')
old = {row['module'] for row in base['sources']} | set(base['external'])
old.update(previous['checks']['new_modules'])
parent = previous['active_chain']['job103']['receipt_sha256']
assert parent == '49ee4225be762db5a8a944251f425e1098dc0c9b770fb9de46164b39726f9fd4'
assert [s['job'] for s in receipt['deltas']] == [104, 105]
counts = []
for stage in receipt['deltas']:
    assert stage['rank'] == 523 and stage['recorded_reimport'] == 'PASS'
    assert stage['parent'] == parent
    parent = stage['active']['receipt_sha256']
    units = stage['checks']['new_modules']
    module = stage['equivalence'].split('.')[0]
    pending, visited = [module], set()
    while pending:
        name = pending.pop()
        if name in old or name in visited:
            continue
        path = root / 'lean' / (name + '.lean')
        assert digest(path) == units[name][path.name]
        visited.add(name)
        pending.extend(imports(path))
    assert visited == units.keys()
    old.update(visited)
    counts.append(len(visited))
    audit = root / 'audit' / (module + 'Audit.lean')
    assert digest(audit) == stage['checks']['active_files'][audit.name]
    assert set(imports(audit)) <= old
assert counts == [4, 6]
assert parent == 'c635de80226a761cefadb4f16ea912fcfd9aa5fdc998df190e8be346a55e0339'
assert sum(counts) == len(list((root / 'lean').glob('*.lean')))
print('PASS: ten modules in the two-stage import delta, closed against JOB103.')
