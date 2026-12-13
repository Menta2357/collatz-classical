"""Verify artifacts, proof inputs and affine books. Python 3.10+."""

import argparse
from math import gcd
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
AXIOM_REPORT = re.compile(r"'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, detail):
    if not ok:
        raise SystemExit(detail)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads((ROOT / path).read_text())


def checked_path(parent, name, checksum):
    file=parent/name
    require(file.is_file() and not file.is_symlink() and file.resolve().is_relative_to(parent),
            f"Unsafe or missing path: {name}")
    require(digest(file)==checksum,f"SHA-256 mismatch: {name}")
    return file


def check_manifest():
    found=set()
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        checksum,name=line.split("  ",1)
        require(name not in found,f"Manifest duplicate: {name}")
        checked_path(ROOT,name,checksum)
        found.add(name)
    files={p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
           if p.is_file() and p.name!="SHA256SUMS"}
    require(files==found,"Manifest does not describe the complete package.")
    print(f"Manifest: {len(found)} verified files.")


def imports(path):
    return [dep for line in re.findall(r"^import[ \t]+([^\n]+)",path.read_text(),re.M)
            for dep in line.split("--",1)[0].split()]


def check_dependencies():
    envelope=read_json("dependencies.json")
    external=set(envelope["external"])
    modules={}
    for entry in envelope["sources"]:
        name=entry["module"]
        path=checked_path(REPO,entry["path"],entry["sha256"])
        require(name not in modules and set(imports(path))<=modules.keys()|external,
                f"Import order or source missing: {name}")
        modules[name]=path
    print(f"Import closure: {len(modules)} exact sources; {len(external)} external imports.")
    return modules,external


def axiom_reports(log):
    return {name:[s.strip() for s in axioms.split(",") if s.strip()]
            for name,axioms in AXIOM_REPORT.findall(log)}


def check_receipts(modules,external):
    receipts=read_json("receipts.json")
    audits={}
    for name,receipt in receipts.items():
        require(receipt["lean_version"]=="4.21.0" and receipt["independent_import"]
                and receipt["scope_status"].startswith("PASS") and name in modules,name)
        for file,checksum in receipt["published_files"].items():
            checked_path(ROOT,file,checksum)
        audit=ROOT/"audit"/f"Audit{name}.lean"
        require(set(imports(audit))<=modules.keys()|external,f"Audit imports: {name}")
        log=(ROOT/"audit"/f"Audit{name}.txt").read_text()
        recorded=axiom_reports(log)
        require(recorded==receipt["axioms"] and recorded
                and all(set(l)<=STANDARD for l in recorded.values()),f"Axioms: {name}")
        audits[audit]=recorded
    print(f"{len(audits)} independent audit transcripts; {sum(map(len,audits.values()))} axiom reports.")
    already={item for log in audits.values() for item in log}
    all_names={module+"."+t for module in receipts
               for t in re.findall(r"^theorem (\w+)\b",modules[module].read_text(),re.M)}
    extra=ROOT/"audit"/"CheckRemaining.lean"
    rest=axiom_reports(extra.with_suffix(".txt").read_text())
    queries=re.findall(r"^#print axioms ([\w.]+)$",extra.read_text(),re.M)
    require(imports(extra)==["Base0Return45"] and set(queries)==set(rest) and set(rest)|already==all_names
            and all(set(l)<=STANDARD for l in rest.values()),"Supplementary audit")
    for report in audits.values():
        for key in set(rest)&set(report):
            require(set(rest[key])==set(report[key]),f"Conflicting audits of {key}")
    audits[extra]=rest
    print(f"Additional public theorems: {len(set(rest)-already)}. All {len(all_names)} public theorems accounted for.")
    return audits


def affine(label,t,step):
    c,m={"L":(377,3**13),"S":(5,3**9),"X":(2,3),"Y":(20,27)}[label]
    return c+m*t,m*step


def follow(pair,book,end):
    word,k,o,B=book
    x,p=pair
    y,d=map(int,end)
    count=cost=0
    require(k==len(word) and x>0 and p>0, f"Bad domain or clock: {book}")
    for i,letter in enumerate(word):
        require(letter in "EO" and p%2==0 and x%2==(letter=="O"),
                f"Nonuniform parity at step {i} of {word}")
        if letter=="O":
            x,p=3*x+1,3*p
            count,cost=count+1,3*cost+2**i
        x,p=x//2,p//2
    require((x,p,count,cost)==(y,d,o,int(B)), f"Endpoint or cost: {word}")
    require((y<<k,d<<k)==(3**o*pair[0]+cost,3**o*pair[1]), f"Affine identity: {word}")


def check_return(t,D,u,U,guard,arms):
    residue,modulus=guard
    require(0<u<t<D and 0<U<D, "Return must lower the parameter for every j")
    require(u>=residue and (u-residue)%modulus==U%modulus==0, "Destination guard")
    for label,(left,right) in zip("LS",arms,strict=True):
        require(left["terminal"]==right["terminal"],f"Different terminals on {label}")
        follow(affine(label,t,D),left["book"],left["terminal"])
        follow(affine(label,u,U),right["book"],right["terminal"])


def check_row(t,D):
    r=read_json("data/row250.json")
    require((r["t"],r["D"])==(250,2048),"Wrong row")
    idx=(45+196608*r["t"],196608*r["D"])
    require(idx[0]<45+196608*t and idx[1]*(9*2**29)<196608*D,"Original price")
    aux=[tuple(map(int,c)) for c in r["c"]]
    require(len(aux)==3 and len(r["meetings"])==4,"Wrong transfer count")
    for i,p in aux:
        require(0<i<idx[0] and 0<p<=idx[1], "Auxiliary index not smaller")
        require(i%2==1 and p%32==0 and i%32!=15, "Parity or phase")
        for m in (3,8192):
            require((i+1)%gcd(m,p)!=0, f"Excluded by modulus {m}")
        if i%4==1:
            require((81*((i-1)//4)+25)%gcd(32,81*p//4)!=0, "Check neighbor guard")
    # Starting at L, each forward implication turns X(i) into Y(i).
    left=[affine("L",r["t"],r["D"])]+[affine("Y",*a) for a in aux]
    right=[affine("X",*a) for a in aux]+[affine("S",r["t"],r["D"])]
    for x,y,m in zip(left,right,r["meetings"],strict=True):
        follow(x,m["left"],m["terminal"])
        follow(y,m["right"],m["terminal"])


def check_entry():
    # Physical connection of the implication I(t) to the original pair.
    a,b=(45,196608),(25,110592)
    follow(affine("X",*a),("OEOOOEOOOOEOEEOO",16,11,437933),affine("L",0,1))
    follow(affine("X",*b),("OEEOEEOOEOEE",12,5,1769),affine("S",0,1))
    follow(affine("Y",*a),("OOEE",4,2,5),affine("Y",*b))
    require(b[0]<a[0] and b[1]<a[1],"b must be smaller than a")
    for i,p in (a,b):
        require(p%32==0 and i%2==1 and i%32!=15, "Entry phase")
        require(all((i+1)%gcd(m,p)!=0 for m in (3,8192)),"Entry divisibility")
        require(i%4==1 and (81*((i-1)//4)+25)%gcd(32,81*p//4)!=0, "Neighbor guard")
    print("Three original paths checked. Transfer(b) uses the smaller-index hypothesis.")


def check_declarations(modules):
    """Cross-check the 44 affine statements, independently of their Lean proofs."""
    text=modules["Base0Return45"].read_text()
    def match(name,label,t,D,endpoint,book):
        y,d=endpoint
        w,k,o,B=book
        statement=f'theorem {name} (j : Nat) : Path ({label} ({t}+{D}*j)) {k} ({y}+{d}*j) {o} {B} "{w}" := by'
        require(''.join(statement.split()) in compact, f"Lean / data mismatch: {name}")
    compact=''.join(text.split())
    row=read_json("data/row250.json")
    starts=[(row["t"],row["D"]),*row["c"],(row["t"],row["D"])]
    for i,meeting in enumerate(row["meetings"]):
        match(f"lowL{i}","L" if i==0 else "Y",*starts[i],meeting["terminal"],meeting["left"])
        match(f"lowR{i}","S" if i==3 else "X",*starts[i+1],meeting["terminal"],meeting["right"])
    def bridge(prefix,t,D,u,U,arms):
        for label,(left,right) in zip("LS",arms,strict=True):
            for side,x,dx,r in (("From",t,D,left),("To",u,U,right)):
                match(prefix+"Bridge"+label+side,label,x,dx,r["terminal"],r["book"])
    p=read_json("data/odd.json")
    bridge("shifted",p["origin"],p["step"],p["target"],p["targetStep"],[p["L"],p["S"]])
    for n,r in enumerate(read_json("data/early.json"),1):
        bridge(f"early{n}",r["t"],r["D"],r["u"],r["U"],zip(r["from"],r["to"],strict=True))
    for formula in ('Path (X (originalA t)) 16 (L t) 11 437933 "OEOOOEOOOOEOEEOO"',
                    'Path (X (originalB t)) 12 (S t) 5 1769 "OEEOEEOOEOEE"',
                    'Path (Y (originalA t)) 4 (Y (originalB t)) 2 5 "OOEE"',
                    '∀ i, i<bound → i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i → Transfer i'):
        require(''.join(formula.split()) in compact, f"Original statement mismatch: {formula}")
    print("44 parameterized paths and three entry paths match the Lean statements.")


def check_bodies(modules):
    check_declarations(modules)
    check_entry()
    source=modules["Base0Anchor45"].read_text()
    for tau,h in [(0,41),(121,52)]:
        for label in "LS":
            pat=rf'theorem {label}{tau}_base\s*:\s*Path \({label} {tau}\) (\d+) 2 (\d+) (\d+)\s+"([EO]+)"'
            match=re.search(pat,source)
            require(match, f"Missing anchor {label}{tau}")
            k,o,B,word=match.groups()
            k,o,B=map(int,(k,o,B))
            require(h>=k,"Bad anchor width")
            d=3**((13 if label=="L" else 9)+o)*2**(h-k)
            follow(affine(label,tau,2**h),(word,k,o,B),(2,d))
            follow((2,4*d),("EO",2,1,2),(2,3*d))
    p=read_json("data/odd.json")
    t,D,u,U=map(int,(p["origin"],p["step"],p["target"],p["targetStep"]))
    require((t,D,u,U)==(7113,2**48,250,9*2**40),"Wrong odd domain")
    require((9*t-17,9*D)==(256*u,256*U),"Wrong shift")
    require(tuple(p["L"][i]["book"][1] for i in (0,1))==(48,40),"L clocks")
    require(tuple(p["S"][i]["book"][1] for i in (0,1))==(44,36),"S clocks")
    check_return(t,D,u,U,(250,2048),[p["L"],p["S"]])
    check_row(t,D)
    print("Four anchor lifts and EO, shifted return and four meetings for row 250 verified.")
    early=read_json("data/early.json")
    require(len(early)==8,"Missing early returns")
    seen=[(t,D),(0,2**41),(121,2**52)]
    for r in early:
        x,b=r["t"],r["D"]
        require(all((x-y)%gcd(b,c) for y,c in seen),"Overlapping domains")
        seen.append((x,b))
        check_return(x,b,r["u"],r["U"],r["paid"],zip(r["from"],r["to"],strict=True))
    print("Eight additional physical returns verified. Their target implications remain inputs.")


def rebuild(modules,audits):
    version=subprocess.check_output(["lean","--version"],text=True)
    require("version 4.21.0," in version,version)
    with tempfile.TemporaryDirectory() as work:
        paths=[work,os.environ.get("LEAN_PATH","")]
        env=os.environ | {"LEAN_PATH":os.pathsep.join(p for p in paths if p)}
        lean=["lean","-j1","-s65536","-DwarningAsError=true","-DElab.async=false"]
        for module,source in modules.items():
            obj=Path(work)/Path(*module.split(".")).with_suffix(".olean")
            obj.parent.mkdir(parents=True,exist_ok=True)
            print(module,flush=True)
            subprocess.run([*lean,"-o",str(obj),source.name],cwd=source.parent,env=env,check=True)
        for audit,expected in audits.items():
            log=subprocess.check_output([*lean,audit.name],cwd=audit.parent,env=env,text=True)
            require(axiom_reports(log)==expected,f"New audit differs: {audit.name}")


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--lean",action="store_true",help="Rebuild the pinned source closure and reimport the audits.")
    args=parser.parse_args()
    check_manifest()
    modules,external=check_dependencies()
    audits=check_receipts(modules,external)
    check_bodies(modules)
    if args.lean:
        rebuild(modules,audits)
