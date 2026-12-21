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
BASE = '18196628b349ae758adcdb585b9fa53b97dd5755'
ENTRY = 'CollatzResidualBase0Rank0P53Down273'
BASELINE_RECEIPT = 'a1ff1236d79c205cb7c2fb3d4448ca9167b1f32b3ea2d85eca67583638e35db6'
ACTIVE_RECEIPT = 'd8a3d7761098cceddbb28d7602c86005952fa5f79d3c4d81824980d38668a24e'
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
    common.require(visited == modules.keys() and len(modules) == 827, 'Source closure differs.')
    common.require(released == {f.stem for f in (ROOT / 'lean').glob('*.lean')}
                   and len(released) == 264, 'Release source set differs.')
    print('827 pinned sources, 264 in this package.')
    return modules, external


STAGES = ['Phase1107Nine','FrontierOuterFull','Host24','HostAll','HostMulti',
          'J61','Ports45','Net15','Net11','Down273']
ALIAS = 'Entrada545875ExactWidened'
EXACT_SOURCE = '2edd5e608fc96f894c7c335a6170aa5d7a18e018bc0c1ca95145aa68b8b8d373'


def check_receipts(common, modules, external):
    evidence = read(ROOT / 'receipts.json')
    previous = evidence['baseline_receipt_sha256']
    stages = evidence['stages']
    expected = ['CollatzResidualBase0Rank0P53'+s for s in STAGES]
    common.require(previous == BASELINE_RECEIPT and [s['module'] for s in stages] == expected,
                   'Integrated order differs.')
    audits = []
    for stage in stages:
        module = stage['module']
        common.require(stage['previous_receipt_sha256'] == previous, f'Receipt link: {module}')
        previous = stage['receipt_sha256']
        common.require(stage['independent_import'] == 'PASS' and stage['lean_version'] == TOOLCHAIN
                       and stage['parents_recompiled'] == 0, f'Status: {module}')
        common.require(common.digest(modules[module]) == stage['source_sha256'], f'Source pin: {module}')
        common.require(f'{module}.convergence_iff_remaining' in stage['axioms'], f'Scope: {module}')
    common.require(previous == ACTIVE_RECEIPT, 'Wrong published cut.')

    for record in stages + evidence['supplementary_reimports']:
        source = common.checked_path(ROOT,record['audit_source'],record['audit_source_sha256'])
        axioms = record['axioms']
        common.require(set(common.imports(source)) <= modules.keys() | external
                       and all(set(values) <= common.STANDARD for values in axioms.values()), source.name)
        audits.append((source,axioms))
    common.require(len(audits)==16,'Audit set differs.')

    exact = evidence['recovered_exact68']
    common.require(exact['source_sha256']==EXACT_SOURCE
                   and common.digest(modules[ALIAS])==EXACT_SOURCE
                   and (ROOT/'audit/CheckExactFallback.lean').read_bytes()==modules[ALIAS].read_bytes(),
                   'Exact68 alias is not a literal copy.')
    dep = {r['module']:r for r in read(ROOT/'dependencies.json')['sources']}
    common.require(dep[ALIAS]['audited_object_sha256']==exact['named_object_sha256']
                   and dep[ALIAS]['historical_audited_object_sha256']==exact['historical_object_sha256']
                   and dep['Union1107Wide68']['audited_object_sha256']==exact['same_consumer_object_sha256'],
                   'Exact68 object ledger.')
    count = sum(
        not ((n%27)%3==0 or n%27==26)
        or (n%3==0 and not (((n//3)%27)%3==1 or (n//3)%27==20))
        for n in range(81)
    )
    common.require(count==68,'Exact68 finite guard count.')
    print('10 integrated reimports, six supplementary records and the Exact68 source alias checked.')
    return audits


SHIFT = re.compile(r'shift_meet\s+\( ([xy])p \s* ⟨(\d+),\s*(\d+)⟩\) \s*(\d+) \s+'
                   r'\(([xy])p \s* ⟨(\d+),\s*(\d+)⟩\) \s*(\d+)',re.X)
AFFINE = re.compile(r'^def (F\d+|A|J|B|C) \(t : Nat\) := (\d+)\+(\d+)\*t$',re.M)


def check_routes(common, repository, modules):
    baseline=repository/'outputs/COLLATZ_P53_PHASE69_BALANCE522_20261216'
    table=read(common.checked_path(baseline,'evidence/rank521.json',
                                  'a0aa7a7f65e99e96575701cfc8d3890addda0ed12e02ee7b6da0c46b26ac45a0'))
    bridge=modules['P53Bridge73'].read_text()
    extra=re.search(r'def weights522[^\n]*⟨(\d+),(\d+),(\d+)⟩',bridge)
    weights=table['weights']+[tuple(map(int,extra.groups()))]
    common.require(len(table['rows'])==521 and 'def rows523 := row :: rows522' in
                   modules['R107Reduced'].read_text(), 'Frozen Range523 ledger.')

    def descends(left,right):
        a,da=left
        b,db=right
        lower=max([1]+[w for m,r,w in weights if a%m==r and da%m==0])
        upper=max([1]+[w for m,r,w in weights if (b-r)%gcd(m,db)==0])
        return (4096*upper*(2*b+1)<729*lower*(2*a+1)
                and 4096*upper*db<=729*lower*da)

    def decode(parts):
        side,a,d,k=parts
        return side,(int(a),int(d)),int(k)

    def terminal(arm):
        side,index,steps=arm
        x,dx=common.from_index(side.upper(),index)
        start,slope=x,dx
        count=addition=0
        word=[]
        for step in range(steps):
            bit=x%2
            common.require(dx%2==0, f'Nonuniform parity: {arm}')
            word.append('EO'[bit])
            factor=1+2*bit
            count+=bit
            addition=factor*addition+(bit<<step)
            x,dx=(factor*x+bit)//2,factor*dx//2
        common.replay((start,slope,x,dx,''.join(word),count,addition))
        return x,dx

    def meetings(text):
        output=[]
        for steps in SHIFT.findall(text):
            pair=decode(steps[:4]),decode(steps[4:])
            common.require(terminal(pair[0])==terminal(pair[1]), f'Terminal mismatch: {pair}')
            output.append(pair)
        return output

    all_targets=[]
    for name,count in (('Net15',15),('Net11',11)):
        text=modules[name].read_text()
        target,source=text.split('def target',1)[1].split('def phase',1)[0].split('def source',1)
        targets=[tuple(map(int,p)) for p in re.findall(r'\| \.p\d+, t => (\d+)\+(\d+)\*t',target)]
        defs={k:(int(a),int(d)) for k,a,d in AFFINE.findall(text)}
        sources=[defs[k] for k in re.findall(r'\| \.p\d+, t => (F\d+) t',source)]
        links=meetings(text)
        common.require(len(targets)==len(sources)==count and len(links)==2*count,name)
        for j,(a,b) in enumerate(zip(targets,sources)):
            x,y=links[2*j:2*j+2]
            oriented=[('x',a),('x',b),('y',b),('y',a)]
            common.require([arm[:2] for arm in (*x,*y)]==oriented and descends(a,b),f'{name} port {j}')
        all_targets.extend(targets)

    text=modules['Down273'].read_text()
    defs={k:(int(a),int(d)) for k,a,d in AFFINE.findall(text)}
    A,J,B,C=(defs[k] for k in 'AJBC')
    links=meetings(text)
    expected=[(('x',J),('x',B)),(('y',B),('x',C)),(('y',C),('y',J)),
              (('x',A),('x',J)),(('y',J),('y',A))]
    common.require([tuple(arm[:2] for arm in pair) for pair in links]==expected
                   and descends(J,B) and descends(J,C),'DOWN273 orientation or rank.')
    all_targets.extend((A,J))
    common.require(all((a-b)%gcd(m,n) for (a,m),(b,n) in combinations(all_targets,2)),
                   'Target progressions of NET15, NET11 and DOWN273 overlap.')
    print('57 affine meetings and the scoped strict rank and target separation checks passed.')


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
    check_routes(common,repository,modules)
    if args.rebuild_with_lean:
        rebuild(common,modules,audits,args.rebuild_with_lean)
    print('PASS')
