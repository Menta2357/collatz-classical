"""Verify the closed NET56 release and optionally reproduce its Lean reimports."""
import argparse
import hashlib
import importlib.util
import json
from itertools import combinations
from math import gcd
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
BASE = '3bc83c8739bb99bed309c5f2efe0aa5b21c89f5d'
ENTRY = 'CollatzResidualBase0Rank0P53Phase1107Net56'
BASELINE_RECEIPT = 'a12b902214fe3489632b812af554b083f016108d96087b31e9258066061e31df'
NET56_RECEIPT = 'a1ff1236d79c205cb7c2fb3d4448ca9167b1f32b3ea2d85eca67583638e35db6'
TOOLCHAIN = '4.21.0'


def read(file):
    return json.loads(file.read_text())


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


def check_dependencies(common, repository):
    graph = read(ROOT / 'dependencies.json')
    common.require(graph['base'] == BASE and graph['root'] == ENTRY, 'Release anchors differ.')
    external = set(graph['external'])
    common.require(external == {'Init','Lean','Std'}, 'Unexpected external imports.')
    modules, parents, released = {}, {}, set()
    for entry in graph['sources']:
        name, origin, path = (entry[key] for key in ('module','origin','path'))
        common.require(name not in modules and origin in {'release','baseline'}
                       and re.fullmatch(r'[0-9a-f]{64}', entry['audited_object_sha256']), name)
        if origin == 'release':
            common.require(path == f'lean/{name}.lean', name)
            parent = ROOT
            released.add(name)
        else:
            common.require(path.startswith('outputs/') and Path(path).name == f'{name}.lean', name)
            parent = repository
        file = common.checked_path(parent, path, entry['sha256'])
        parents[name] = set(common.imports(file)) - external
        common.require(parents[name] <= modules.keys(), f'Import order or source missing: {name}')
        modules[name] = file
    pending, visited = [ENTRY], set()
    while pending:
        name = pending.pop()
        if name not in visited:
            visited.add(name)
            pending.extend(parents[name])
    common.require(visited == modules.keys() and len(modules) == 563, 'Source closure differs.')
    common.require(released == {f.stem for f in (ROOT / 'lean').glob('*.lean')}
                   and len(released) == 76, 'Release source set differs.')
    print('563 pinned sources, 76 in this package.')
    return modules, external


def check_receipts(common, modules, external):
    evidence = read(ROOT / 'receipts.json')
    previous = evidence['baseline_receipt_sha256']
    stages = evidence['stages']
    common.require(previous == BASELINE_RECEIPT and len(stages) == 9, 'Receipt anchors differ.')
    audits = []
    for stage in stages:
        module = stage['module']
        common.require(stage['previous_receipt_sha256'] == previous, f'Receipt link: {module}')
        previous = stage['receipt_sha256']
        common.require(stage['independent_import'] == 'PASS' and stage['lean_version'] == TOOLCHAIN
                       and stage['parents_recompiled'] == 0, f'Status: {module}')
        common.require(common.digest(modules[module]) == stage['source_sha256'], f'Source pin: {module}')
        source = common.checked_path(ROOT, stage['audit_source'], stage['audit_source_sha256'])
        axioms = stage['axioms']
        common.require(set(common.imports(source)) <= modules.keys() | external
                       and f'{module}.convergence_iff_remaining' in axioms
                       and all(set(values) <= common.STANDARD for values in axioms.values()), module)
        audits.append((source, axioms))
    common.require(previous == NET56_RECEIPT and stages[-1]['module'] == ENTRY, 'Wrong closed cut.')
    print(f'{len(audits)} recorded independent reimports with {sum(len(a) for _,a in audits)} axiom reports.')
    return audits


def check_arithmetic(common, repository, modules):
    source = modules['Phase1107AdaptiveDirect'].read_text().split('def rows', 1)[1].split(']', 1)[0]
    row_text = re.findall(r'⟨([^⟩]+)⟩', source)
    classes = []
    common.require(len(row_text) == 7, 'NET56 direct rows.')
    for raw in row_text:
        a,d,n,b,s,ox,cx,wx,oy,cy,wy,zx,zy = json.loads('['+raw+']')
        for side, odd, add, word, z in (('X',ox,cx,wx,zx),('Y',oy,cy,wy,zy)):
            start,slope = common.from_index(side,(a,d))
            common.require(len(word) == n and slope == (z<<n) and s == 3**odd*z, 'Physical ledger.')
            common.replay((start,slope,b,s,word,odd,add))
        common.require(a%2048==1107 and d%134217728==0 and a%134217728!=11239179347%134217728,
                       'Separation from the previously active 1107 cut.')
        common.require(9*d%54==0, 'Ternary guard period.')
        classes.extend((a+d*t,9*d) for t in range(9) if (a+d*t)%54!=9)
    common.require(len(classes)==56 and all((a-b)%gcd(m,n) for (a,m),(b,n) in combinations(classes,2)),
                   'Number or disjointness of guarded progressions.')

    earlier = repository / 'outputs/COLLATZ_P53_PHASE69_BALANCE522_20261216'
    table = read(common.checked_path(earlier,'evidence/rank521.json',
                                    'a0aa7a7f65e99e96575701cfc8d3890addda0ed12e02ee7b6da0c46b26ac45a0'))
    bridge = modules['P53Bridge73'].read_text()
    spec_row = re.search(r'def rows522[^\n]*⟨(\d+),(\d+),(\d+),(\d+)⟩',bridge)
    spec_weight = re.search(r'def weights522[^\n]*⟨(\d+),(\d+),(\d+)⟩',bridge)
    added = re.search(r'def row[^\n]*⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩',
                      modules['R107Links'].read_text())
    rows = [list(map(int,added.groups()))] + table['rows'] + [list(map(int,spec_row.groups()))]
    weights = table['weights'] + [list(map(int,spec_weight.groups()))]
    for a,da,b,db in rows:
        lower = max([1]+[w for m,r,w in weights if a%m==r and da%m==0])
        upper = max([1]+[w for m,r,w in weights if (b-r)%gcd(m,db)==0])
        common.require(4096*upper*(2*b+1)<729*lower*(2*a+1) and 4096*upper*db<=729*lower*da,
                       f'Range523 edge {a} -> {b}.')
    common.require(len(rows)==523,'Range523 cardinality.')
    print('14 physical arms, 56 disjoint guarded progressions and 523 rank rows checked.')


def rebuild(common, modules, audits, lean):
    version = subprocess.check_output([lean,'--version'],text=True)
    common.require(f'version {TOOLCHAIN},' in version,version)
    with tempfile.TemporaryDirectory() as work:
        env = os.environ | {'LEAN_PATH':work}
        flags = ['-j1','-s65536','-DwarningAsError=true','-DElab.async=false']
        for name,source in modules.items():
            output=Path(work)/Path(*name.split('.')).with_suffix('.olean')
            output.parent.mkdir(parents=True,exist_ok=True)
            print(name,flush=True)
            subprocess.run([lean,*flags,'-o',str(output),source.name],cwd=source.parent,env=env,check=True)
        for source,expected in audits:
            log=subprocess.check_output([lean,*flags,source.name],cwd=source.parent,env=env,text=True)
            new=common.axiom_reports(log)
            common.require({k:set(v) for k,v in new.items()}=={k:set(v) for k,v in expected.items()},source.name)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository',type=Path,default=ROOT.parents[1])
    parser.add_argument('--rebuild-with-lean',metavar='LEAN')
    args = parser.parse_args()
    repository = args.repository.resolve()
    common = common_verifier(repository)
    common.check_manifest()
    modules,external = check_dependencies(common,repository)
    audits = check_receipts(common,modules,external)
    check_arithmetic(common,repository,modules)
    if args.rebuild_with_lean:
        rebuild(common,modules,audits,args.rebuild_with_lean)
    print('PASS')
