"""Verify the L15 extension package with Python 3.10+."""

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
INTEGRATION = "CollatzResidualBase0Rank0K1L15"


def compact(path):
    return "".join(path.read_text().split())


def x(index):
    return 3 * index + 2


def y(index):
    return 27 * index + 20


def walk(start, clock):
    current, odds, additive = start, 0, 0
    for step in range(clock):
        if current % 2:
            current = 3 * current + 1
            odds += 1
            additive = 3 * additive + 2**step
        current //= 2
    require(current * 2**clock == 3**odds * start + additive, "Physical ledger")
    return current


def check_books(modules):
    books = dict(base.declared_books(modules["Base0Rank1_128"]))
    for residue in (12, 24):
        name = f"Base0K1L15Even{residue}"
        source = modules[name].read_text()
        expected = {f"r{residue}_96{side}{j}" for side in "LR" for j in range(10)}
        used = set(re.findall(r"Base0Rank1_128\.(r\d+_96[LR]\d+)", source))
        require(used == expected and used <= books.keys(), f"Referenced paths: {name}")
        for path in sorted(used):
            base.replay(books[path])
    print("Replayed 40 inherited affine physical ledgers from the two even transfers.")


def return_control(path, fields, wanted):
    match = re.search(r"^theorem controlGood : Good((?:\s+\d+){6})\s+:= by", path.read_text(), re.M)
    require(match and list(map(int, match[1].split())) == fields, f"Lean control signature: {path.name}")
    q, n, d, t, h, delta = fields
    H = 18 + n
    a = 3249 + 3456 * q
    M, e = 3985 + 32768 * t, 266 + 2187 * t
    R = 3**h * delta
    b, remainder = divmod(R - 9, 12)
    require(a == wanted and q % 3 == 0 and d % 2 == 1 and t % 2 == 1
            and 687 + 729*q == 2**H*d and 2*M + 1 == 3**(H-7)*d, "Reserve")
    require(2187*M + 1093 == 2**15*e and e % 2 == 1
            and h >= 1 and delta % 2 == 1 and e + 1 == 2**h*delta, "Exact valuations")
    require(R % 4 == 1 and remainder == 0, "Return index")
    clock = H + h + 25
    require((walk(x(a), clock), walk(y(a), clock)) == (x(b), y(b)), "Original return cuts")
    return a, b, clock


def check_controls(modules, data):
    controls = {
        "odd": ("Base0K1L15Odds", 152377911371075121),
        "even24": ("Base0K1L15Even24", 34105644594466353),
        "adaptive": (INTEGRATION + "Adaptive", 2182955985547791921),
        "even12": ("Base0K1L15Even12", 28405776316075569),
    }
    require(set(data) == set(controls), "Control list")
    for branch, (name, index) in controls.items():
        a, b, clock = return_control(modules[name], data[branch], index)
        if branch == "odd":
            require(b % 4 == 1 and b % 32 not in (13, 15) and b % 128 not in (103, 127),
                    "Odd return guard")
            q, rem = divmod(b - 3249, 3456)
            c = 1925 + 2048*q
            require(rem == 0 and q % 3 == 1 and c == 53691405752197
                    and walk(x(b), 7) == walk(x(c), 11) and walk(y(c), 4) == y(b),
                    "Odd control first-cut auxiliary")
        elif branch == "adaptive":
            check_paid(modules["Base0L15AdaptiveEven"], a, b, clock)
        else:
            require(b % 96 == int(branch.removeprefix("even")), "Even return phase")
        print(f"{branch}: original a={a}, return b={b}, both clocks {clock}.")


def check_paid(path, a, b, clock):
    source = compact(path)
    require("inductivePaid:Nat→Prop|direct(jkd:Nat)(phase:j%4=1)(pos:0<d)"
            "(entry:3*j+1=2^(k+2)*d)(exit:(3^(k+2)*d)%4=3):Paid(4*j)"
            "|reverse(jkdc:Nat)(phase:j%4=1)(pos:0<d)"
            "(entry:3*j+1=2^(k+2)*d)(exit:3^(k+2)*d=12*c+9)(rest:Paidc):Paid(4*j)" in source,
            "Paid only encodes finite chains ending in a direct exit")
    require(f"theoremreverseThenDirectControl:Join{a}:=by" in source, "Adaptive control signature")
    j, k, d, c = 324497628915777, 0, 243373221686833, 182529916265124
    require(b == 4*j and j % 4 == 1 and d > 0 and 3*j+1 == 2**(k+2)*d
            and 3**(k+2)*d == 12*c+9 and c < b, "Reverse constructor in the control")
    require((walk(x(b), k+6), walk(y(b), k+6)) == (y(c), x(c)), "Reversed arms")
    j, k_last, d = 45632479066281, 0, 34224359299711
    require(c == 4*j and j % 4 == 1 and d > 0 and 3*j+1 == 2**(k_last+2)*d
            and (3**(k_last+2)*d) % 4 == 3, "Direct constructor in the control")
    terminal = walk(x(c), k_last+6)
    require(walk(y(c), k_last+6) == terminal, "Direct arms")
    clock += k + k_last + 12
    require(clock == 56 and walk(x(a), clock) == walk(y(a), clock) == terminal,
            "Original arms of the completed Paid control")
    require(2004 > 1876 and (walk(x(1876), 11), walk(y(1876), 11)) == (y(2004), x(2004)),
            "Expanding reversal control")
    print("Paid control joins at clock 56. The expanding reversal was checked separately.")


def check_scope(modules, audits):
    final = INTEGRATION + "Even12"
    source = compact(modules[final])
    require("theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔"
            "(∀i,i%2=1→Eligible0i→i%32≠15→¬Base0Direct27.Directi→"
            "¬Excludedi→i%128≠103→¬Base0K1FirstCut.Retiredi→¬Base0K1Q0.Removedi→"
            "¬Base0K1Q3.Removedi→¬Base0K1Q6.Removedi→¬Base0K1Direct17.Removedi→"
            "¬Base0K1L15.Removedi→¬Base0K1L15Odds.Removedi→¬Base0K1L15Even24.Removedi→"
            "¬AdaptiveRemovedi→¬Removedi→Transferi)" in source, "Final residual guards")
    require("theoremdisjoint{i:Nat}(hit:Removedi):¬AdaptiveRemovedi" in source
            and "¬AdaptiveRemoved34353∧¬Removed34353" in source, "Disjointness and pending scope")
    report = audits[ROOT / f"audit/Audit{final}.lean"]
    for theorem in ("convergence_iff_exterior", "disjoint", "fresh28405776316075569", "pending34353"):
        require(f"{final}.{theorem}" in report, f"Final independent audit: {theorem}")
    require(34353 == 3249 + 3456*9 and (687 + 729*9) % 2**18, "Pending height")
    print("Residual guards, disjointness, freshness and pending34353 checked against the audited sources.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and rerun the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    check_books(modules)
    check_controls(modules, base.read_json("data/controls.json"))
    check_scope(modules, audits)
    if args.lean:
        base.rebuild(modules, audits)
