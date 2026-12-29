"""Check the transport manifest and the active R370 complement import delta."""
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
    'ff06eddc782b5aa27ff0006a9a6b2bbbb04db4902b57d1410b3b0d8ef5feb974')
assert receipt['independent_reimport'] == 'PASS' and receipt['rank'] == 523
base = read(root.parent / 'COLLATZ_P53_JOB102/dependencies.json')
job103 = read(root.parent / 'COLLATZ_P53_JOB103/receipts.json')
previous = read(root.parent / 'COLLATZ_P53_JOB104_JOB105/receipts.json')
job106 = read(root.parent / 'COLLATZ_P53_JOB106/delta.json')
r370 = read(root.parent / 'COLLATZ_P53_R370_Y58/delta.json')
row232 = read(root.parent / 'COLLATZ_P53_R370_Y58_ROW232/delta.json')
height = read(root.parent / 'COLLATZ_P53_R370_Y58_POSITIVE_HEIGHT/delta.json')
principal = read(root.parent / 'COLLATZ_P53_GAP3_PRINCIPAL/delta.json')
assert principal['active_receipt'] == receipt['parent_receipt_sha256']
certificate = read(root / 'certificate.json')
assert digest(root / 'certificate.json') == receipt['certificate_manifests_sha256']['R370_Y58_COMPLEMENTO_LEAN']
assert receipt['delta'] == certificate['delta']
assert receipt['delta']['height_one_witness'] == 3081275607804113058813
known = {row['module'] for row in base['sources']} | set(base['external'])
known.update(job103['checks']['new_modules'])
for stage in previous['deltas']:
    known.update(stage['checks']['new_modules'])
known.update(job106['new_modules'])
known.update(r370['new_modules'])
known.update(row232['new_modules'])
known.update(height['new_modules'])
known.update(principal['new_modules'])
modules = delta['new_modules']
pending, visited = ['R370Y58ComplementRebase'], set()
while pending:
    name = pending.pop()
    if name in known or name in visited or name.split('.')[0] in base['external']:
        continue
    path = root / 'lean' / (name + '.lean')
    assert digest(path) == modules[name]['source_sha256']
    visited.add(name)
    pending.extend(imports(path))
assert visited == modules.keys() and len(visited) == 2
assert visited == {f.stem for f in (root / 'lean').glob('*.lean')}
assert digest(root / 'Audit.lean') == delta['audit_source_sha256']
assert set(imports(root / 'Audit.lean')) <= known | visited
assert digest(root / 'AuditCertificate.lean') == certificate['sha256']['Audit.lean']
assert set(imports(root / 'AuditCertificate.lean')) <= known | visited
print('PASS: two Lean modules, closed against GAP3 principal.')
