"""Verify the published P53 source graph and reimport evidence."""
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent
repo = root.parent.parent
standard = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((root / name).read_text())


def imports(path):
    return {
        module
        for line in re.findall(r'^import[ \t]+([^\n]+)', path.read_text(), re.M)
        for module in line.partition('--')[0].split()
    }


manifest = dict(line.split(maxsplit=1)[::-1]
                for line in (root / 'SHA256SUMS').read_text().splitlines())
actual = {f.relative_to(root).as_posix() for f in root.rglob('*')
          if f.is_file() and f.name != 'SHA256SUMS'}
assert actual == manifest.keys()
for name, pin in manifest.items():
    assert sha(root / name) == pin, name

graph = read('dependencies.json')
assert graph['base'] == 'ad1b193a0ee9de2c9576668a23b4c818fb9887a9'
external = set(graph['external'])
assert external == {'Init', 'Lean', 'Std'}
rows = {}
dependencies = {}
files = set()
for row in graph['sources']:
    name = row['module']
    assert name not in rows
    path = Path(row['path'])
    assert not path.is_absolute() and '..' not in path.parts
    assert path.name == name + '.lean'
    if row['origin'] == 'release':
        assert path.parent == Path('lean')
        file = root / path
        files.add(path.as_posix())
    else:
        assert row['origin'] == 'baseline' and path.parts[0] == 'outputs'
        file = repo / path
    assert sha(file) == row['sha256'], name
    assert re.fullmatch(r'[a-f0-9]{64}', row['audited_object_sha256']), name
    dependencies[name] = imports(file) - external
    assert dependencies[name] <= rows.keys(), name
    rows[name] = row
assert files == {f.relative_to(root).as_posix() for f in (root / 'lean').glob('*.lean')}

receipts = read('receipts.json')
cut = 'ac1ce0278c3053e20dea59cf7735130d459ca8e8e8c3d4048d76c7df031530cf'
stages = receipts['stages']
assert receipts['cut_receipt_sha256'] == stages[-1]['receipt_sha256'] == cut
assert stages[-1]['module'] == graph['root'] == 'Job102Phase1021SignedGap6Delta'
seen_receipts = set()
pending = []
for stage in stages:
    module = stage['module']
    receipt = stage['receipt_sha256']
    assert receipt not in seen_receipts and re.fullmatch(r'[a-f0-9]{64}', receipt)
    seen_receipts.add(receipt)
    assert stage['independent_import'] == 'PASS'
    assert stage['source_sha256'] == rows[module]['sha256']
    assert stage['audited_object_sha256'] == rows[module]['audited_object_sha256']
    assert stage['axioms'] and all(set(values) <= standard for values in stage['axioms'].values())
    audit = stage['audit_source']
    assert audit.startswith('audit/') and audit in manifest
    assert manifest[audit] == stage['audit_source_sha256']
    assert imports(root / audit) <= rows.keys() | external
    pending.append(module)
visited = set()
while pending:
    name = pending.pop()
    if name not in visited:
        visited.add(name)
        pending.extend(dependencies[name])
assert visited == rows.keys()
print(f'PASS: {len(rows)} pinned sources, {len(files)} new sources, {len(stages)} recorded reimports.')
