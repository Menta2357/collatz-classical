"""Verify artifacts, proof inputs and affine books. Python 3.10+."""

import argparse
from collections import Counter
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
PATH = re.compile(
    r'^theorem (\w+) \(([jtb]) : Nat\) :\s+Path \(([XY]) \((.+?)\)\) '
    r'(\d+) \((.+)\) (\d+) (\d+) "([EO]*)" := by$', re.M
)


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
    return audits


def affine(text,var,defs):
    text=text.strip().replace(" ","")
    symbolic=re.fullmatch(rf"(\w+){var}",text)
    if symbolic and symbolic[1] in defs:
        return defs[symbolic[1]]
    first=slope=0
    for term in text.split("+"):
        if term.isdecimal():
            first+=int(term)
        else:
            monomial=re.fullmatch(rf"(\d+)\*{var}",term)
            require(term==var or monomial,f"Unsupported affine expression: {text}")
            slope+=1 if term==var else int(monomial[1])
    return first,slope


def from_index(side,pair):
    base,slope=pair
    factor,offset=(3,2) if side=="X" else (27,20)
    return factor*base+offset,factor*slope


def declared_books(path):
    text=path.read_text()
    defs={name:affine(expr,"j",{}) for name,expr in
          re.findall(r"^def (\w+) \(j : Nat\) := (\d+\+\d+\*j)$",text,re.M)}
    for name,var,side,start,steps,end,odds,cost,word in PATH.findall(text):
        require(int(steps)==len(word),f"Clock: {path.name}, {name}")
        start=from_index(side,affine(start,var,defs))
        target=re.fullmatch(r"([XY]) (.+)",end)
        if target:
            end=from_index(target[1],affine(target[2].strip("()"),var,defs))
        else:
            end=affine(end,var,defs)
        yield name,(*start,*end,word,int(odds),int(cost))


def replay(book):
    x,dx,y,dy,word,odds,add=book
    odd=cost=0
    start,slope=x,dx
    for clock,step in enumerate(word):
        require(step in "EO" and dx%2==0 and x%2==(step=="O"),f"Parity at {clock}: {book}")
        if step=="O":
            x,dx,odd,cost=3*x+1,3*dx,odd+1,3*cost+2**clock
        x,dx=x//2,dx//2
    require((x,dx,odd,cost)==(y,dy,odds,add),f"Terminal or ledger: {book}")
    require((y<<len(word),dy<<len(word))==(3**odd*start+cost,3**odd*slope),f"Affine coefficients: {book}")


def check_bodies(modules):
    data=read_json("data/physical.json")
    counts=0
    bridges=set()
    for module,books in [*data["books"].items(),("CollatzResidualBase0Rank01Interface",[])]:
        got=[]
        for name,book in declared_books(modules[module]):
            if name in data["bridges"]:
                require(book==tuple(data["bridges"][name]),f"Bridge {name}: body/data mismatch")
                replay(book)
                bridges.add(name)
            else:
                got.append(book)
        want=list(map(tuple,books))
        require(Counter(got)==Counter(want),f"Named physical books differ from data: {module}")
        for book in want:
            replay(book)
        counts+=len(want)
    require(set(data["bridges"])==bridges,"Missing recurrence bridges.")
    replay(data["zero"])
    print(f"{counts} table books, {len(bridges)} bridges and the zero case verified.")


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
