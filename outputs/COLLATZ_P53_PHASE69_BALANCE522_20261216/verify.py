"""Verify the distributed source closure, audit transcripts, paths and rank data."""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from math import gcd
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
BASE = '90e561f5a94ef580ac761ad6fa92ae5e48261aee'
INTEGRATION = 'CollatzResidualBase0Rank0P53Phase55_57_69'
ROOTS = [INTEGRATION, 'P53Next', 'P53Bounds322']
STAGES = ['21_25', '1_27_31', '33_37', '39_677', '29', '217_1557', '43', '49', '55_57_69']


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
    common.require(graph['base'] == BASE and graph['roots'] == ROOTS, 'Release anchors differ.')
    external = set(graph['external'])
    common.require(external == {'Init', 'Lean', 'Std'}, 'Nonstandard external import.')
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

    def closure(roots):
        reached, pending = set(), list(roots)
        while pending:
            name = pending.pop()
            if name not in reached:
                reached.add(name)
                pending.extend(imports[name])
        return reached

    common.require(len(closure([INTEGRATION])) == graph['integrated_sources'] == 482
                   and closure(ROOTS) == files.keys() and len(files) == 489, 'Source closure differs.')
    common.require(released == {f.stem for f in (ROOT / 'lean').glob('*.lean')}
                   and len(released) == 60, 'Release source set differs.')
    print('489 pinned sources, including 60 new files.')
    return files, external


def receipts(common, files, external):
    bundle = read('receipts.json')
    records = bundle['receipts']
    baseline_pin = bundle['baseline_receipt_sha256']
    common.require(len(records) == 25, 'Receipt set differs.')
    known = {'INTEGRATION_P53_PHASE13': baseline_pin}
    known.update({name: row['receipt_sha256'] for name, row in records.items()})
    for name, row in records.items():
        common.require(row['status'].startswith('PASS') and row['sources'] == list(dict.fromkeys(row['sources']))
                       and set(row['sources']) <= files.keys(), f'Receipt: {name}')
        for parent, pin in row.get('parent_receipts_sha256', {}).items():
            common.require(known[parent] == pin, f'Receipt link: {name} to {parent}')
    modules = ['CollatzResidualBase0Rank0P53Phase'+name for name in STAGES]
    previous = 'CollatzResidualBase0Rank0P53Phase13'
    for stage, module in zip(STAGES, modules):
        rec = records['INTEGRATION_P53_'+stage]
        common.require(rec['sources'] == [module] and f'{previous}.Remaining0' in files[module].read_text()
                       and rec['scope']['residual_open'], f'Integrated stage {stage}')
        previous = module
    common.require(records['INTEGRATION_P53_55_57_69']['scope']['pending_witness'] == 73
                   and not records['P53_SELECTOR_BALANCE_521']['scope']['integrated'], 'Final scopes.')

    count = 0
    for audit in bundle['audits']:
        audit_ref = ROOT / audit['source']
        transcript = ROOT / audit['transcript']
        common.require(set(common.imports(audit_ref)) <= files.keys() | external, audit_ref.name)
        reported = common.axiom_reports(transcript.read_text())
        common.require(reported == audit['axioms'] and reported
                       and all(set(l) <= common.STANDARD for l in reported.values()), transcript.name)
        count += len(reported)
    common.require(len(bundle['audits']) == 28 and count == 1244, 'Audit report set differs.')
    for entry in bundle['evidence']:
        common.checked_path(ROOT, entry['path'], entry['original_sha256'])
    print('25 receipts and 28 audit records with 1,244 axiom reports verified.')


def check_books(common, files, data):
    wanted, source_uses = [], 0
    for route in data['phases']:
        start, sources, books = (route[k] for k in ('origin', 'sources', 'books'))
        arms = [(start, 'X'), *((i, side) for i in sources for side in 'XY'), (start, 'Y')]
        common.require([(b['i'], b['arm']) for b in books] == arms, f'Route original: {start}')
        for n, b in enumerate(books):
            common.require(b['k'] == len(b['word']) and b['end'] == books[n^1]['end'],
                           f'Clock or terminal: {start}, arm {n}')
            row = (*common.from_index(b['arm'], b['i']), *b['end'], b['word'], b['odd'], b['add'])
            common.replay(row)
            wanted.append(row)
        source_uses += len(sources)
    lean = [book for _, book in common.declared_books(files['P53Routes521'])]
    common.require(len(wanted) == 244 and source_uses == 107 and Counter(wanted) == Counter(lean),
                   'Lean books and affine replay differ.')
    for sector in (55,57,69):
        observed = []
        for t in range(27):
            i = sector + 2048*t
            hits = [b for m,b in data['supports'] if i%m==b]
            common.require(len(hits) == (i%3 != 2), f'Coverage: {i}')
            observed.append(hits[0] if hits else None)
        common.require(observed == data['grid'][str(sector)]
                       and sum((sector+2048*t)%3 != 2 and (sector+2048*t)%54 != 9 for t in range(27)) == 17,
                       f'Admitted grid: {sector}')
    print('244 Lean paths in 122 meetings, 107 source uses and 51 admitted classes verified.')


def check_ranks(common, files, data, extension):
    row_pattern = re.compile(r'⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩')
    sector_pattern = re.compile(r'⟨(\d+),\s*(\d+),\s*(\d+)⟩')

    def literals(pattern, text):
        return [list(map(int, row)) for row in pattern.findall(text)]

    audit = (ROOT / 'audit/P53_55_57_69_RANK521_Audit521.lean').read_text()
    rows = audit.split('theorem rowsMatch',1)[1].split(']',1)[0]
    weights = audit.split('theorem weightsMatch',1)[1].split(']',1)[0]
    lean_522 = files['P53Bridge73'].read_text()
    extra = lean_522.split('def rows522',1)[1].split(']',1)[0]
    weight = lean_522.split('def weights522',1)[1].split(']',1)[0]
    common.require(literals(row_pattern,rows)==data['rows'] and literals(sector_pattern,weights)==data['weights']
                   and literals(row_pattern,extra)==[extension['extra']]
                   and literals(sector_pattern,weight)==[extension['weight']], 'Lean and recorded lists differ.')

    def decreases(row, weights):
        a, da, b, db = row
        lower = max([1] + [w for m,r,w in weights if a % m == r and da % m == 0])
        upper = max([1] + [w for m,r,w in weights if (b-r) % gcd(db,m) == 0])
        return (4096 * upper * (2*b+1) < 729 * lower * (2*a+1)
                and 4096 * upper * db <= 729 * lower * da)

    rows521, weights521 = data['rows'], data['weights']
    rows522, weights522 = rows521+[extension['extra']], weights521+[extension['weight']]
    common.require(len(rows521)==521 and len(rows522)==522 and all(decreases(row,weights521) for row in rows521)
                   and all(decreases(row,weights522) for row in rows522), 'Rank contraction.')
    common.require(not decreases(extension['extra'], weights521+[[2048,73,16385]]), 'Threshold countercheck.')
    print('521 and 522 dependency rows agree with Lean and pass the affine rank check.')
    return weights521, weights522


def check_balance(common, extension, weights):
    records = extension['witness']
    for i, record in records.items():
        for arm in 'XY':
            b = record[arm]
            start, _ = common.from_index(arm, (int(i),0))
            common.require(b['x'] == start and b['end'] == 1 and b['k'] == len(b['word'])
                           and b['D'] == b['k'] - 2*b['odd'], f'Point ledger {i} {arm}')
            common.replay((start,0,b['end'],0,b['word'],b['odd'],b['add']))
        common.require(record['X']['D']-record['Y']['D']+4==record['delta'], f'Balance at {i}')

    for g in extension['faces']:
        for c, pair in zip(('left','right'),((73,1048576),(13,196608))):
            b=g[c]
            start,slope=common.from_index(g['arm'],pair)
            common.require(b['x']==start and b['k']==len(b['word']),f'Switch clock: {c}')
            common.replay((start,slope,b['end'],g['finalSlope'],b['word'],b['odd'],b['add']))
        common.require(g['left']['end']==g['right']['end'], 'Switch terminal.')
    for i, ws, want in ((73,weights[0],-10),(85,weights[1],-2)):
        def rank(j):
            return (2*j+1)*max([1]+[w for m,r,w in ws if j%m==r])
        bound = (729*rank(i)-1)//4096
        candidates = [j for j in range(1,(bound-1)//2+1,2) if rank(j) <= bound]
        common.require(candidates==[5,9,11] and records[str(i)]['delta']==want
                       and all(records[str(j)]['delta']>0 for j in candidates), f'Balance obstruction at {i}')
    print('The physical switch and point obstructions at 73 and 85 replay.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository',type=Path,default=ROOT.parents[1])
    repository = parser.parse_args().repository.resolve()
    common = common_verifier(repository)
    common.check_manifest()
    files, external = dependencies(common, repository)
    receipts(common, files, external)
    data = read('evidence/rank521.json')
    extension = read('evidence/balance522.json')
    check_books(common, files, data)
    check_balance(common, extension, check_ranks(common, files, data, extension))
    print('PASS')
