"""Verify the A11 443 and Cut205 release with Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
verifier = ROOT.parent / "COLLATZ_BASE0_RANK0_Q12_UNIFORME49_20261213" / "verify.py"
if sha256(verifier.read_bytes()).hexdigest() != "b38d8094e9e8058a3afafecddd0aac12226e6647d72bb2363b5cd83f91f8795c":
    raise SystemExit("Unexpected version of the parent verifier.")
spec = spec_from_file_location("uniform_verifier", verifier)
parent = module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(parent)
base = parent.base
base.ROOT = ROOT
require = base.require
compact = parent.compact
LEAF = "Base0A11443"
FINAL = "CollatzResidualBase0Rank0A11443"
PRIOR = "CollatzResidualBase0Rank0A11Favorable"
PHASE63 = "CollatzResidualBase0Rank0Phase63"
PHASE117 = "CollatzResidualBase0Rank0Phase117"
LEAF_RECEIPT = "27479ef960d6aad0ff8be7fe6f4552f5f88ad1a5b4cdc2d5555dc16ac526e458"
FINAL_RECEIPT = "588d5de596d9f7ec83ca00b115a3ada24ceb6722f7f74929e26fb0668470598a"
PRIOR_RECEIPT = "4eb1af86d45342fd35336acd179ca5ba25d7d33a60a7be8c535594f0eea97173"

CUT = "Base0A11Cut205"
CUT_FINAL = "CollatzResidualBase0Rank0A11Cut205"
CUT_RECEIPT = "4c9a27d360bb89253139d2ed6f2b7365e5c405f739714c74bafbccf9aa0ea8b1"
CUT_FINAL_RECEIPT = "7bdb82da9dc93771b5098a656427a769af85c0bb705ab04a8822b59999950b24"


def check_release(modules):
    records = base.read_json("receipts.json")
    require(set(records) == {LEAF,FINAL,CUT,CUT_FINAL} and records[LEAF]["receipt_sha256"] == LEAF_RECEIPT
            and records[FINAL]["receipt_sha256"] == FINAL_RECEIPT, "Exact joint release receipt set")
    require(records[LEAF]["parent_receipts_sha256"] == [PRIOR_RECEIPT]
            and set(records[FINAL]["parent_receipts_sha256"]) == {LEAF_RECEIPT,PRIOR_RECEIPT},
            "443 receipt graph")
    require(records[CUT]["receipt_sha256"] == CUT_RECEIPT
            and records[CUT_FINAL]["receipt_sha256"] == CUT_FINAL_RECEIPT
            and records[CUT]["parent_receipts_sha256"] == [FINAL_RECEIPT]
            and set(records[CUT_FINAL]["parent_receipts_sha256"]) == {FINAL_RECEIPT,CUT_RECEIPT},
            "Cut205 receipt graph")
    previous = ROOT.parent / "COLLATZ_A11_RANGO_KADM_20261213" / "receipts.json"
    old = json.loads(previous.read_text())
    require(old[PRIOR]["receipt_sha256"] == PRIOR_RECEIPT, "Published A11 favorable receipt")
    require(base.imports(modules[LEAF]) == [PRIOR] and base.imports(modules[FINAL]) == [LEAF]
            and base.imports(modules[CUT]) == [FINAL] and base.imports(modules[CUT_FINAL]) == [CUT]
            and len(modules) == 269, "Exact pinned import closure")


def read_books(path):
    source = path.read_text()
    defs = parent.definitions(source)
    books = {}
    for name, var, origin, clock, terminal, odds, cost, word in parent.PATH.findall(source):
        require(int(clock) == len(word) and name not in books, f"Clock or duplicate: {path.name}.{name}")
        books[name] = (*parent.point(origin, var, defs), *parent.point(terminal, var, defs),
                       word, int(odds), int(cost))
    return books


def check_books(modules):
    source = modules[LEAF].read_text()
    defs = parent.definitions(source)
    require(defs["a"] == (443, 2048) and defs["b"] == (221, 1024)
            and all(0 < b < a for a,b in zip(defs["a"],defs["b"],strict=True)),
            "Original and strictly smaller source")
    books = read_books(modules[LEAF])
    require(set(books) == {"aX","bX","aY","bY"}, "The four original 443 books")
    for arm, terminal, clocks in (("X",(749,3456),(4,3)), ("Y",(632,2916),(9,8))):
        for index, clock in zip(("a","b"),clocks,strict=True):
            book = books[index+arm]
            require(book[:2] == base.from_index(arm, defs[index]) and book[2:4] == terminal
                    and len(book[4]) == clock, f"443 meeting on {arm} side")
            base.replay(book)
    inherited = {"Base0Lift1Paths": 8, PHASE63: 22, PHASE117: 12}
    for module, count in inherited.items():
        historical = read_books(modules[module])
        named = set(re.findall(rf"\b{module}\.(\w+)\b", source)) & historical.keys()
        require(len(named) == count, f"Exact imported books used from {module}")
        for name in sorted(named):
            base.replay(historical[name])
    print("Replayed all four new affine Path declarations and the 42 inherited books used by the 443 proof.")


def check_scope(modules,audits):
    leaf = compact(modules[LEAF].read_text())
    final = compact(modules[FINAL].read_text())
    require("theoremtransferFamily(rem:Remaining0)(q:Nat)(ternary:aq%3≠2):Transfer(aq)" in leaf
            and "transferViaBq(transferMiddleremqternary)" in leaf
            and "by_casesexceptional:q%27=25" in leaf, "443 transfer premise and exception")
    require([q for q in range(27) if (221+1024*q)%54==9] == [25] and (1024*27)%54==0,
            "The single sector-54 overlap class")
    for position, base_index, modulus, j0, jstep in (
            (0,63,162,159,512), (1,9,162,330,512), (2,117,324,250,256)):
        require((221+1024*(25+27*position),1024*81) ==
                (base_index+modulus*j0,modulus*jstep), f"Overlap branch {position}")
    require("defNewlyRemoved(i:Nat):Prop:=PriorAdmittedi∧¬Removedi∧i%2048=443" in final
            and "(∀i,PriorAdmittedi→¬Removedi→i%2048≠443→Transferi)" in final,
            "Exact new 443 exclusion under the favorable parent")
    require(443+2048*2 == 4539 and 4539%3 != 2 and (158+729*2+1)%4 == 1
            and 973%2048 != 443, "Fresh and pending controls")
    for module, names in (
        (LEAF, ("transferMiddle","transferFamily","restore","fresh4539")),
        (FINAL, ("remaining_iff","convergence_iff_remaining","convergence_iff_exterior",
                 "disjoint","fresh4539","pending973")),
    ):
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{name}" in report for name in names), f"Independent audit: {module}")
    audit=(ROOT / f"audit/Audit{LEAF}.txt").read_text()
    require("Base0A11443.price (q : Nat) : 0 < Base0A11443.b q ∧ Base0A11443.b q < Base0A11443.a q"
            in audit, "Independently checked price signature")
    print("Exact new exclusion, transfer premise, three inherited overlap branches, fresh4539 and pending973 checked.")


def check_cut(modules, audits):
    source = modules[CUT].read_text()
    defs = parent.definitions(source)
    require(defs["a"] == (205,256) and defs["b"] == (115,144)
            and all(0<b<a for a,b in zip(defs["a"],defs["b"],strict=True)),
            "Cut205 original and smaller source")
    b, db = defs["b"]
    require((b%16,db%16) == (3,0) and (b%3,db%3) == (1,0) and
            all(b%16 != residue%16 for residue in (443,205)),
            "Cut205 source phase and separation from both supports")
    books = read_books(modules[CUT])
    require(set(books) == {"aX","bX","aY","bY"}, "The four original Cut205 books")
    for arm, terminal, clocks in (("X",(587,729),(8,4)), ("Y",(3125,3888),(4,0))):
        for index, clock in zip(("a","b"),clocks,strict=True):
            book = books[index+arm]
            require(book[:2] == base.from_index(arm, defs[index]) and book[2:4] == terminal
                    and len(book[4]) == clock, f"Cut205 meeting on {arm} side")
            base.replay(book)
    leaf = compact(source)
    final = compact(modules[CUT_FINAL].read_text())
    require("theoremsupport_iff(i:Nat):Removed205i↔i%256=205" in leaf
            and "theoremtransferFamily(rem:Remaining0)(t:Nat):Transfer(at)" in leaf
            and "exactrem_(priorBtdirect)favorableno443no205" in leaf, "Cut205 exact support and reduced premise")
    require("defRemaining0:Prop:=Base0A11Cut205.Remaining0" in final
            and "(∀i,PriorAdmittedi→¬Removedi→i%2048≠443→i%256≠205→Transferi)" in final,
            "Cut205 adds only its own filter")
    require(973 == 205+256*3 and 973%2048 != 443 and
            2845%2048 != 443 and 2845%256 != 205 and (3*507)%4 != 3,
            "Fresh973 and pending2845 controls")
    for module, names in (
        (CUT, ("support_iff","aX","aY","payB","transferFamily","restore","fresh973")),
        (CUT_FINAL, ("remaining_iff","convergence_iff_remaining","convergence_iff_exterior","fresh973","pending2845")),
    ):
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{name}" in report for name in names), f"Independent audit: {module}")
    print("Replayed four Cut205 books and checked the exact incremental guard, fresh973 and pending2845.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned closure and rerun the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    check_release(modules)
    check_books(modules)
    check_scope(modules,audits)
    check_cut(modules,audits)
    if args.lean:
        base.rebuild(modules, audits)
