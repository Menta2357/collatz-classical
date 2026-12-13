"""Verify the RESERVA15 and CORTE58/Q12 release with Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
verifier = ROOT.parent / "COLLATZ_BASE0_RANKS_20261213" / "verify.py"
if sha256(verifier.read_bytes()).hexdigest() != "956089623f0d13ef3ddb64cfb08892cac0c5a67927942656018a94bd1de4ff0f":
    raise SystemExit("Unexpected version of the parent verifier.")
spec = spec_from_file_location("rank_verifier", verifier)
base = module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(base)
base.ROOT = ROOT
require = base.require
RESERVE = "Base0Reserve15"
CUT = "Base0Corte58Q12"
INTEGRATED_RESERVE = "CollatzResidualBase0Rank0Reserve15"
FINAL = "CollatzResidualBase0Rank0Corte58Q12"
PREVIOUS = "CollatzResidualBase0Rank0K1Q9"

AFFINE = re.compile(r"^def (\w+) \(([jz]) : Nat\) := (\d+)\+(\d+)\*\2$", re.M)
PATH = re.compile(
    r'^theorem (\w+) \(([jz]) : Nat\) :\s+Path \(([XY]) \((\w+) \2\)\) '
    r'(\d+) \(([^\n]+)\) (\d+) (\d+)\s+"([EO]*)" := by$', re.M
)


def compact(text):
    return "".join(text.split())


def indices(source):
    return {name: (int(start), int(slope)) for name, _, start, slope in AFFINE.findall(source)}


def read_books(source):
    definitions = indices(source)
    books = {}
    for name, var, arm, index, clock, terminal, odds, cost, word in PATH.findall(source):
        start = base.from_index(arm, definitions[index])
        image = re.fullmatch(rf"([XY]) \((\w+) {var}\)", terminal)
        end = base.from_index(image[1], definitions[image[2]]) if image else base.affine(terminal, var, {})
        require(name not in books and int(clock) == len(word), f"Clock or duplicate: {name}")
        books[name] = {"origin": [arm, index], "start": list(start), "end": list(end),
                       "word": word, "book": [int(clock), int(odds), int(cost)]}
    return books


def replay(books, expected):
    require(books.keys() == expected, "Exact set of affine physical ledgers")
    for row in books.values():
        _, odds, cost = row["book"]
        base.replay([*row["start"], *row["end"], row["word"], odds, cost])


def check_chain(books, definitions, path_pairs, chain, bound=1):
    original, *sources = chain
    for name in sources:
        require(all(0 < bound*b < a for a, b in zip(definitions[original], definitions[name])),
                f"Price for {name} vs {original}")
    for pair, before, after in zip(path_pairs, chain, [*sources, original], strict=True):
        left, right = (books[name] for name in pair)
        require(left["origin"] == ["X" if before == original else "Y", before]
                and right["origin"] == ["Y" if after == original else "X", after]
                and left["end"] == right["end"], f"Physical meeting and orientation: {pair}")


def check_reserve(source, books):
    pairs = [("aX", "b1X"), ("b1Y", "b2X"), ("b2Y", "b3X"), ("b3YZero", "aY")]
    definitions = indices(source)
    replay(books, {name for pair in pairs for name in pair})
    check_chain(books, definitions, pairs, ["a", "b1", "b2", "b3"])
    q, stride = definitions["q"]
    require((q, stride) == (21305, 32768) and gcd(729, stride) == 1
            and (687+729*q) % stride == 0, "RESERVA15 divisibility")
    a, da = definitions["a"]
    require((a, da) == (3249+3456*q, 3456*stride) and a+2*da == 300125745,
            "RESERVA15 original index and witness")
    require("theoremtransferFamily(rem:Remaining0)(j:Nat):Transfer(aj)" in compact(source),
            "RESERVA15 transfer premise")
    print("RESERVA15: four affine meetings through three smaller sources.")


def check_cut(source, books):
    definitions = indices(source)
    groups = [
        ("c58", ["a58", "b58"], 10),
        ("h13", ["a13", "b13_1", "b13_2", "b13_3"], 1),
        ("h12", ["a12", "b12_1", "b12_2", "b12_3", "b12_4", "b12_5"], 1),
    ]
    expected = {"qPrefixX", "qPrefixY"}
    for prefix, chain, bound in groups:
        pairs = [(f"{prefix}_{i}_0", f"{prefix}_{i}_1") for i in range(len(chain))]
        expected.update(name for pair in pairs for name in pair)
        check_chain(books, definitions, pairs, chain, bound)
    replay(books, expected)
    a, da = definitions["a58"]
    require(da == 2**58 and (a-3249) % 16 == 0 and gcd(da//16, 3456//16) == 8,
            "CORTE58 K1 congruence coefficients")
    overlap = [s for s in range(27) if (a+da*s-3249) % 3456 == 0]
    require(overlap == [4] and (27*da) % 3456 == 0 and a >= 3249,
            "CORTE58 is removed only outside K1, s mod 27 != 4")
    require("defRemoved58(i:Nat):Prop:=∃s,s%27≠4∧i=a58s" in compact(source),
            "CORTE58 exclusion guard")
    check_q12(source, books, definitions)
    print("CORTE58 and Q12: twelve affine meetings and two original 60-step prefixes.")


def check_q12(source, books, definitions):
    a, da = definitions["aQ"]
    q, dq = definitions["qQ"]
    require(a == 44721 and (a, da) == (3249+3456*q, 3456*dq), "Q12 original indices")
    v, dv = definitions["V"]
    require((v, dv) == (1414790, 3**45) and gcd(dv, 4096) == 1
            and (v+862*dv) % 4096 == 0 and v % 4096 != 0, "Q12 exact h >= 12 guard")
    require(definitions["z13"] == (862, 8192) and definitions["z12"] == (4958, 8192),
            "Q12 decomposition of z")
    for phase in ("13", "12"):
        z, dz = definitions[f"z{phase}"]
        require((v+dv*z) % 8192 == (0 if phase == "13" else 4096)
                and definitions[f"a{phase}"] == (a+da*z, da*dz),
                f"Q12 branch {phase} valuation and index")
        for arm, name, clock in (("X", f"h{phase}_0_0", 66),
                                  ("Y", f"h{phase}_{3 if phase == '13' else 5}_1", 72)):
            prefix = books[f"qPrefix{arm}"]
            row = books[name]
            require(prefix["origin"] == [arm, "aQ"] and prefix["book"][0] == 60
                    and row["book"][0] == clock and row["word"].startswith(prefix["word"]),
                    f"Q12 original {arm} clock")
    require(tuple(books["qPrefixY"]["end"]) == (v, dv), "Q12 original Y cut gives V")
    require("theoremtransferQ12(rem:Remaining0)(z:Nat)(high:4096∣Vz):Transfer(aQz)" in compact(source),
            "Q12 exterior transfer premise")


def exterior(source):
    prefix = "theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔(∀i,"
    header = compact(source).split(prefix, 1)
    require(len(header) == 2 and "→Transferi):=" in header[1], "Exterior signature")
    return header[1].split("→Transferi):=", 1)[0].split("→")


def check_scope(modules, audits):
    previous_guards = exterior(modules[PREVIOUS].read_text())
    reserve_guards = exterior(modules[INTEGRATED_RESERVE].read_text())
    final_guards = exterior(modules[FINAL].read_text())
    require(previous_guards[-1] == "¬Removedi" and
            reserve_guards == [*previous_guards[:-1], "¬Base0K1Q9.Removedi", "¬Removedi"],
            "RESERVA15 preserves all Q9 exterior guards")
    require(final_guards == [*reserve_guards[:-1], "¬Base0Reserve15.Removedi", "¬Removed58i", "¬RemovedQ12i"],
            "Final integration preserves all RESERVA15 exterior guards")
    checks = {
        RESERVE: ("reserve15_iff", "transferFamily", "fresh2"),
        INTEGRATED_RESERVE: ("convergence_iff_exterior", "fresh300125745", "pending44721"),
        CUT: ("transferQ12", "overlapK1", "reserve12_iff", "disjoint", "fresh58_2", "fresh13", "fresh12"),
        FINAL: ("convergence_iff_exterior", "removedQ12_iff", "noRemoved58", "pending44721"),
    }
    for module, theorems in checks.items():
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{theorem}" in report for theorem in theorems), f"Independent audit: {module}")
    print("Exterior guards, fresh witnesses, disjointness and pending44721 checked against the audited sources.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and rerun the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    data = base.read_json("data/physical.json")
    reserve, cut = (modules[name].read_text() for name in (RESERVE, CUT))
    require(data == {RESERVE: read_books(reserve), CUT: read_books(cut)}, "Physical data differ from Lean")
    check_reserve(reserve, data[RESERVE])
    check_cut(cut, data[CUT])
    check_scope(modules, audits)
    if args.lean:
        base.rebuild(modules, audits)
