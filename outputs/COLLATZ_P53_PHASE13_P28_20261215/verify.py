"""Check the published sources, audit records, affine books and dependency rank."""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from math import gcd
from pathlib import Path
import re
import runpy
import sys


ROOT = Path(__file__).resolve().parent
HEAD = 'a6bc3429cdfccc04972256f815ca0be0cc2bccee'
RANK_PARENT_MODULES = ('FourRank', 'Seven', 'RankSeven', 'P28N19', 'P28Joint')
ROW = re.compile(r'⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩')
SECTOR = re.compile(r'⟨(\d+),\s*(\d+),\s*(\d+)⟩')


def read(name):
    return json.loads((ROOT / name).read_text())


def common_verifier(repository):
    filename = repository / 'outputs/COLLATZ_BASE0_RANKS_20261213/verify.py'
    expected = '956089623f0d13ef3ddb64cfb08892cac0c5a67927942656018a94bd1de4ff0f'
    if hashlib.sha256(filename.read_bytes()).hexdigest() != expected:
        raise SystemExit('Published common verifier pin differs.')
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location('collatz_shared_verify', filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.ROOT = ROOT
    return module


def dependencies(common, repository):
    graph = read('dependencies.json')
    common.require(graph['base'] == HEAD, 'Baseline hash differs.')
    external = set(graph['external'])
    common.require(all(n.split('.')[0] in {'Init', 'Lean', 'Std'} for n in external),
                   'Nonstandard external import.')
    files, imports, released = {}, {}, set()
    for entry in graph['sources']:
        name, origin, path = (entry[key] for key in ('module', 'origin', 'path'))
        common.require(name not in files and origin in {'release', 'baseline'}
                       and re.fullmatch(r'[0-9a-f]{64}', entry['audited_object_sha256']),
                       f'Duplicate or malformed entry: {name}')
        if origin == 'release':
            common.require(path == f'lean/{name}.lean', f'Release path: {name}')
            parent = ROOT
            released.add(name)
        else:
            common.require(path.startswith('outputs/') and Path(path).name == f'{name}.lean',
                           f'Baseline path: {name}')
            parent = repository
        file = common.checked_path(parent, path, entry['sha256'])
        imports[name] = set(common.imports(file)) - external
        common.require(imports[name] <= files.keys(), f'Import order or source missing: {name}')
        files[name] = file
    common.require(graph['root'] == 'CollatzResidualBase0Rank0P53Phase13', 'Wrong proof root.')
    reached, pending = set(), [graph['root']]
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(imports[name])
    common.require(reached == files.keys() and len(files) == 429, 'Source closure differs.')
    common.require(released == {f.stem for f in (ROOT / 'lean').glob('*.lean')}
                   and len(released) == 148, 'Release source set differs.')
    print('429 checked sources, including 148 new sources.')
    return files, external


def audits(common, files, external):
    receipts = read('receipts.json')
    names = {
        'INTEGRATION_P53_PHASE13', 'INTEGRATION_P53_SEVEN_E199', 'P53_13_TOTAL',
        'P28_19_31_LEAN', 'P28_31_PHASE13_JOINT',
    }
    common.require(names == receipts.keys(), 'Receipt set differs.')
    count = 0
    for name, receipt in receipts.items():
        common.require(receipt['status'] == 'PASS_LEAN_AND_SEPARATE_IMPORT'
                       and receipt['lean_version'] == '4.21.0', name)
        for file, pin in receipt['source_object_hashes'].items():
            if file.endswith('.lean') and Path(file).stem in files:
                common.require(common.digest(files[Path(file).stem]) == pin, file)
        if 'axiom_reports' not in receipt:
            common.require(name == 'P28_19_31_LEAN', name)
            continue
        audit = ROOT / 'audit' / f'{name}.lean'
        common.require(set(common.imports(audit)) <= files.keys() | external, audit.name)
        reported = common.axiom_reports(audit.with_suffix('.txt').read_text())
        common.require(reported == receipt['axiom_reports'] and reported
                       and all(set(l) <= common.STANDARD for l in reported.values()), name)
        count += len(reported)
    common.require(count == 62, 'Axiom report count differs.')
    print('5 normalized receipts, 4 independent reimport records, 62 reports with standard axioms.')


def books(common, files):
    data = read('evidence/phase13-books.json')
    declared = dict(common.declared_books(files['Books13']))
    wanted = [(data['target'], 'X')]
    wanted.extend((index, arm) for index in data['sources'] for arm in 'XY')
    wanted.append((data['target'], 'Y'))
    records = data['books']
    common.require(len(records) == len(declared) == len(wanted) == 10, 'Phase 13 paths.')
    for j, (book, origin) in enumerate(zip(records, wanted)):
        common.require((book['i'], book['arm']) == origin and len(book['word']) == book['k'],
                       f'Original or clock of phase 13 path {j}.')
        row = (*common.from_index(book['arm'], book['i']), *book['end'],
               book['word'], book['odd'], book['add'])
        common.require(declared[f'p{j:02d}'] == row, f'Lean/evidence mismatch in phase 13 path {j}.')
        common.replay(row)
    for left, right in zip(records[::2], records[1::2]):
        common.require(left['end'] == right['end'], 'Phase 13 terminal mismatch.')
    replay = runpy.run_path(str(ROOT / 'evidence/p28_replay.py'))['check_chain']()
    common.require(json.loads(json.dumps(replay)) == read('evidence/p28-books.json'),
                   'P28 replay differs from the recorded evidence.')
    print('10 phase 13 paths, 38 P28 path instances and four margins checked.')


def ranks(common, sources):
    data = read('evidence/rank.json')
    rank_source = sources['Rank13'].read_text()
    old_weights = sources['RankSeven'].read_text().split('def weights', 1)[1].split('def newRows', 1)[0]
    new_weights = rank_source.split('def weights', 1)[1].split('def rank', 1)[0]
    weights = [tuple(map(int, row)) for row in SECTOR.findall(new_weights + old_weights)]

    old = []
    for name in RANK_PARENT_MODULES:
        text = sources[name].read_text()
        if 'P28' not in name:
            text = text.split('\ntheorem', 1)[0]
        old.extend(tuple(map(int, row)) for row in ROW.findall(text))

    def named_rows(name):
        body = rank_source.split(f'def {name} ', 1)[1].split(']', 1)[0]
        return [tuple(map(int, row)) for row in ROW.findall(body)]

    recorded = [tuple(r) for r in data['rows']]
    common.require(len(old) == 219 and len(recorded) == 258, 'Rank row counts.')
    common.require(Counter(recorded[:252]) == Counter(old + named_rows('switches'))
                   and recorded[252:] == named_rows('uniformRows') + named_rows('longRows'),
                   'Lean rank rows differ from their data.')
    common.require([w for _, _, w in weights[:2]] == data['weights13and941'] == [15553, 3],
                   'Updated weights differ.')

    def decreases(row, weights):
        a, da, b, db = row
        lower = max([1] + [w for m, r, w in weights if a % m == r and da % m == 0])
        upper = max([1] + [w for m, r, w in weights if (b-r) % gcd(db, m) == 0])
        return (4096 * upper * (2*b+1) < 729 * lower * (2*a+1)
                and 4096 * upper * db <= 729 * lower * da)

    common.require(all(decreases(row, weights) for row in recorded), 'Contraction failed.')
    for coordinate, row in ((0, data['critical']), (1, data['p28'][0])):
        altered = weights.copy()
        m, r, w = altered[coordinate]
        altered[coordinate] = (m, r, w-1)
        common.require(tuple(row) in recorded and not decreases(row, altered),
                       'Recorded boundary countercheck failed.')
    print('252 and 258 dependency rows checked, including the two lower-weight failures.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository', type=Path, default=ROOT.parents[1])
    repository = parser.parse_args().repository.resolve()
    common = common_verifier(repository)
    common.check_manifest()
    files, external = dependencies(common, repository)
    audits(common, files, external)
    books(common, files)
    ranks(common, files)
    print('PASS')
