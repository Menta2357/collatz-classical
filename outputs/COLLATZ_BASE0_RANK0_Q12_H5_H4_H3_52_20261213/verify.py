"""Verify the Q12 H5/H4 and guarded H3 release with Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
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
FIRST = "Base0Q12H5H4R0"
H4 = "Base0Q12H4RPos"
H3 = "Base0Q12H3_52"
PARENT = "CollatzResidualBase0Rank0Corte58Q12"
MID = "CollatzResidualBase0Rank0Q12H5H4R0"
FINAL = "CollatzResidualBase0Rank0Q12H4H3_52"
GROUPS = {"H7": (94, 128, 5), "H6": (30, 128, 7), "H5": (62, 64, 3),
          "R14": (14, 128, 3), "R78": (78, 128, 2)}
FIXED = {
    H4: "ax bx bY cx cy dx dy ay ax1 ex ey fx fy".split(),
    H3: "ax1 ex ey fx ay fy".split(),
}
AFFINE = re.compile(r"^def (\w+) \(([jnz]) : Nat\) := (\d+)\+(\d+)\*\2$", re.M)
PATH = re.compile(
    r'^theorem (\w+) \(([jn]) : Nat\) :\s+Path \(([XY]) (.+?)\) '
    r'(\d+) \(([^\n]+)\) (\d+) (\d+)\s+"([EO]*)" := by$', re.M
)


def compact(text):
    return "".join(text.split())


def indices(source):
    return {name: (int(start), int(slope)) for name, _, start, slope in AFFINE.findall(source)}


def specialize(line, start, slope):
    a, da = line
    return a+da*start, da*slope


def read_books(source, q):
    definitions = indices(source)
    books = {}
    for name, var, arm, start, clock, terminal, odds, cost, word in PATH.findall(source):
        if name == "y65":
            require(arm == "Y" and start == "(Base0Corte58Q12.aQ (14+32*j))", "Q12 clock-65 origin")
            index, pair = "aQ (14+32*j)", specialize(q, 14, 32)
        else:
            origin = re.fullmatch(rf"\((\w+) {var}\)", start)
            require(origin is not None, f"Original index: {name}")
            index, pair = origin[1], definitions[origin[1]]
        require(name not in books and int(clock) == len(word), f"Clock or duplicate: {name}")
        books[name] = {"origin": [arm, index], "start": list(base.from_index(arm, pair)),
                       "end": list(base.affine(terminal, var, {})), "word": word,
                       "book": [int(clock), int(odds), int(cost)]}
    return books


def replay(books, names):
    require(books.keys() == set(names), "Exact affine book set")
    for row in books.values():
        _, odds, cost = row["book"]
        base.replay([*row["start"], *row["end"], row["word"], odds, cost])


def check_first(source, books, q, V):
    definitions = indices(source)
    expected = {"y65"}
    phase = set()
    for group, (residue, modulus, count) in GROUPS.items():
        a = f"a{group}"
        chain = [a, *(f"b{group}_{j}" for j in range(1, count+1))]
        require(definitions[a] == specialize(q, residue, modulus), f"Original {group} index")
        for b in chain[1:]:
            require(all(0 < n < m for m, n in zip(definitions[a], definitions[b])), f"Price: {b}")
        for j, (left, right) in enumerate(zip(chain, [*chain[1:], a], strict=True)):
            names = [f"{group.lower()}_{j}_{i}" for i in (0, 1)]
            expected.update(names)
            lb, rb = (books[key] for key in names)
            require(lb["origin"] == ["X" if left == a else "Y", left]
                    and rb["origin"] == ["Y" if right == a else "X", right]
                    and lb["end"] == rb["end"], f"Physical meeting and orientation: {group}, {j}")
        classes = set(range(residue, 4096, modulus))
        require(not phase & classes, "First selector subfamilies overlap")
        phase.update(classes)
    replay(books, expected)
    require(books["y65"]["book"][0] == 65 and
            [v % 2 for v in books["y65"]["end"]] == [0, 1], "Clock-65 parity")
    require("defDelta(z:Nat):Prop:=(z%32=30∧z%4096≠862)∨z%64=14" in compact(source),
            "First incremental exclusion")
    q12 = {z for z in range(4096) if (V[0]+V[1]*z) % 4096 == 0}
    require(q12 == {862} and phase == {z for z in range(4096) if z % 32 == 30 or z % 64 == 14}
            and len(phase-q12) == 191, "First selector incremental count")
    return phase-q12


def value(pair, n):
    return pair[0]+pair[1]*n


def odd_cost(k):
    return 3**k-2**k


def orbit_book(origin, clock, expected):
    end, odds, additive = origin, 0, 0
    for j in range(clock):
        if end % 2:
            end = 3*end+1
            odds += 1
            additive = 3*additive+2**j
        end //= 2
    require((end, odds, additive) == expected, f"Absolute book at clock {clock}")


def check_h4(source, books, q, V, prior):
    replay(books, FIXED[H4])
    definitions = indices(source)
    require(definitions["z"] == (46, 64) and definitions["a"] == specialize(q, 46, 64),
            "H4 positive family index")
    require((V[0]+46*V[1]) % 32 == 16 and (64*V[1]) % 32 == 0
            and not prior.intersection(range(46, 4096, 64)), "H4 positive valuation and disjointness")
    a, da = definitions["a"]
    require(all(0 < n < m for name in ("b", "cidx", "d", "e", "f")
                for m, n in zip((a, da), definitions[name])), "H4 smaller auxiliary indices")
    for n, wanted in ((0, 1), (3, 3)):
        cut = value(definitions["t"], n)
        k = ((cut+1) & -(cut+1)).bit_length()-1
        L = 3**k*((cut+1)//2**k)
        Ya = 27*value(definitions["a"], n)+20
        require(k >= 2 and L % 4 == wanted, "H4 parameter control")
        if wanted == 3:
            end = (3*L-1)//4
            orbit_book(Ya, 66+k, (end, 39+k, 3**(k+1)*5927484912834604697 +
                                  2**64*(3*odd_cost(k)+2**(k+1))))
            orbit_book(27*value(definitions["d"], n)+20, 10+k,
                       (end, 4+k, 3**k*275+2**8*odd_cost(k)))
        else:
            h, end = k-1, (L-1)//4
            orbit_book(Ya, 67+h, (end, 39+h, 3**k*5927484912834604697+2**64*odd_cost(k)))
            orbit_book(27*value(definitions["f"], n)+20, 27+h,
                       (end, 14+h, 3**k*33122983+2**24*(6*odd_cost(h)+2**(h+2))))


def good(i):
    return (i % 2 == 1 and i % 32 not in (15, 17) and i % 64 != 45
            and i % 128 not in (103, 127))


def check_h3(source, books, q, V, prior):
    replay(books, FIXED[H3])
    definitions = indices(source)
    require(definitions["z"] == (6, 16) and definitions["a"] == specialize(q, 6, 16)
            and (V[0]+6*V[1]) % 16 == 8 and (16*V[1]) % 16 == 0
            and not prior.intersection(range(6, 4096, 16)), "H3 valuation and disjointness")
    require("defG(i:Nat):Prop:=i%2=1∧i%32≠15∧i%32≠17∧i%64≠45∧i%128≠103∧i%128≠127"
            in compact(source), "H3 source guard")
    exact = re.search(r"GoodResidues=\[([\d,]+)\]:=by", compact(source))
    all_good = [i for i in range(128) if good(i)]
    require(exact and list(map(int, exact[1].split(","))) == all_good and len(all_good) == 52,
            "52 residues of source i")
    j, h, u, i = 75880, 3, 7005448626260694300492383, 141860334681779059584970755
    require(f"⟨{j},{h},{u},{i},rfl,?_,?_,?_,?_⟩" in compact(source), "Lean H3 witness")
    a = value(definitions["a"], j)
    require(value(definitions["t"], j)+1 == 2**(h+3)*u and u % 2 == 1
            and 3**(h+1)*u == 4*i+3 and i % 3 == 0 and good(i) and a < i,
            "H3 witness and source guard")
    orbit_book(27*value(definitions["f"], j)+20, 28+h,
               (3*i+2, 15+h, 3**(h+2)*33122983+2**23*odd_cost(h+3)))
    orbit_book(27*a+20, 68+h, (27*i+20, 42+h, 3**(h+4)*5927484912834604697 +
                               2**63*(3*odd_cost(h+3)+2**(h+4))))


def exterior(source):
    prefix = "theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔(∀i,"
    header = compact(source).split(prefix, 1)
    require(len(header) == 2 and "→Transferi):=" in header[1], "Exterior signature")
    return header[1].split("→Transferi):=", 1)[0].split("→")


def check_scope(modules, audits):
    before, mid, final = (exterior(modules[name].read_text()) for name in (PARENT, MID, FINAL))
    require(before[-2:] == ["¬Removed58i", "¬RemovedQ12i"] and
            mid == [*before[:-2], "¬Base0Corte58Q12.Removed58i", "¬Base0Corte58Q12.RemovedQ12i", "¬Removedi"]
            and final == [*mid[:-1], f"¬{FIRST}.Removedi", f"¬{H4}.Removedi", f"¬{H3}.Removedi"],
            "Both integrations preserve all earlier exterior guards")
    checks = {
        FIRST: ("selector", "restore", "y65"),
        MID: ("convergence_iff_exterior", "delta_iff", "guard32", "guardH4R0", "pending44721"),
        H4: ("selector", "restore", "normalBooks", "shiftedBooks"),
        H3: ("selector", "restore", "goodResiduesCount", "absoluteBooks", "freshWitness"),
        FINAL: ("convergence_iff_exterior", "h4_iff", "h3_iff", "freshH4", "freshH3", "disjoint", "pending44721"),
    }
    for module, theorems in checks.items():
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{theorem}" in report for theorem in theorems), f"Independent audit: {module}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and rerun the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    data = base.read_json("data/physical.json")
    original = indices(modules["Base0Corte58Q12"].read_text())
    q, V = original["aQ"], original["V"]
    sources = {name: modules[name].read_text() for name in (FIRST, H4, H3)}
    require(data == {name: read_books(source, q) for name, source in sources.items()},
            "Physical data differ from Lean")
    first = check_first(sources[FIRST], data[FIRST], q, V)
    check_h4(sources[H4], data[H4], q, V, first)
    check_h3(sources[H3], data[H3], q, V, first | set(range(46, 4096, 64)))
    check_scope(modules, audits)
    print("70 fixed affine books, both H4 endings, and both H3 witness books replayed.")
    print("191 new classes in the first exclusion, disjoint later guards, and pending44721 checked.")
    if args.lean:
        base.rebuild(modules, audits)
