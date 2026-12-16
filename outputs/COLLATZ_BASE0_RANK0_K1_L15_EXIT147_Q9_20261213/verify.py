"""Verify the L15 EXIT147 and Q9 release with Python 3.10+."""

import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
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
EXIT = "Base0K1Exit147"
Q9 = "Base0K1Q9"
EXIT_INTEGRATION = "CollatzResidualBase0Rank0K1L15Exit147"
FINAL = "CollatzResidualBase0Rank0K1Q9"
CONTROL = 18758172939108191793


def compact(path):
    return "".join(path.read_text().split())


def step(start, clock):
    for _ in range(clock):
        start = (3*start + 1)//2 if start % 2 else start//2
    return start


def check_path(source, books, name, binder, start, numeric_start, end, numeric_end):
    x, dx, y, dy, word, odds, cost = books[name]
    require((x, dx) == numeric_start and (y, dy) == numeric_end, f"Affine coordinates: {name}")
    signature = f'theorem{name}{binder}:Path{start}{len(word)}{end}{odds}{cost}"{word}":=by'
    require(signature in source, f"Lean physical signature: {name}")
    base.replay(books[name])


def check_exit(modules, books, control):
    source = compact(modules[EXIT])
    require("defc(z:Nat):=147+384*z" in source and "defterminal(z:Nat):=281+729*z" in source,
            "EXIT147 affine bridge")
    require("inductiveExit147:Nat→Prop|last(jkDz:Nat)(phase:j%4=1)(pos:0<D)"
            "(entry:3*j+1=2^(k+2)*D)(exit:3^(k+2)*D=12*cz+9):Exit147(4*j)"
            "|reverse(jkDnext:Nat)(phase:j%4=1)(pos:0<D)(entry:3*j+1=2^(k+2)*D)"
            "(exit:3^(k+2)*D=12*next+9)(rest:Exit147next):Exit147(4*j)" in source,
            "Finite reversals with an EXIT147 terminal")
    q, n, d, t, h, delta = control["reserve"]
    j, k, D, z = control["last"]
    require(f"theoremcontrolGood:Good{q}{n}{d}{t}{h}{delta}:=by"
            in compact(modules[EXIT_INTEGRATION]), "Reserve witness differs from Lean")
    require(f"exactExit147.last{j}{k}{D}{z}" in source, "Last constructor differs from Lean")
    H, e = 18+n, 266+2187*t
    R, M = 3**h*delta, 3985+32768*t
    a = 3249+3456*q
    require(a == CONTROL and q % 3 == 0 and d % 2 == t % 2 == 1
            and 687+729*q == 2**H*d and 2*M+1 == 3**(H-7)*d, "EXIT147 reserve")
    require(e % 2 == 1 and 2187*M+1093 == 2**15*e
            and h >= 1 and delta % 2 == 1 and e+1 == 2**h*delta and R % 4 == 1,
            "EXIT147 valuation and cut")
    b, c = 4*j, 147+384*z
    require(R == 12*b+9 and j % 4 == 1 and D > 0 and 3*j+1 == 2**(k+2)*D
            and 3**(k+2)*D == 12*c+9 and c % 16 == 3, "EXIT147 last inversion")
    entry_clock = H+h+25
    require((step(3*a+2, entry_clock), step(27*a+20, entry_clock)) == (3*b+2, 27*b+20),
            "Original return cut")
    require((step(3*b+2, k+6), step(27*b+20, k+6)) == (27*c+20, 3*c+2),
            "Last inversion swaps the arms")
    require(entry_clock + k+6 + 7 == 62, "Original EXIT147 clock")
    for side in "XY":
        bridge = f"bridge{side}"
        full = f"control{side}Book"
        start = base.from_index(side, (147, 384))
        check_path(source, books, bridge, "(z:Nat)", f"({side}(cz))",
                   start, "(terminalz)", (281, 729))
        check_path(source, books, full, "", f"({side}{a})", base.from_index(side, (a, 0)),
                   "22611647685846710", (281+729*z, 0))
        require(len(books[bridge][4]) == 7 and len(books[full][4]) == 62, "Recorded EXIT147 clocks")
    print("EXIT147: two affine seven-step bridges and both 62-step original ledgers.")


def check_q9(modules, books):
    source = compact(modules[Q9])
    definitions = {"q": (9, 201326592), "a": (34353, 695784701952), "b": (4293, 86973087744)}
    for name, (start, slope) in definitions.items():
        require(f"def{name}(z:Nat):={start}+{slope}*z" in source, f"Q9 progression: {name}")
    a, da = definitions["a"]
    b, db = definitions["b"]
    q, dq = definitions["q"]
    require((a, da) == (8*b+9, 8*db) == (3249+3456*q, 3456*dq)
            and 0 < b < a and 0 < db < da, "Q9 price and both affine coefficients")
    require((q % 196608, dq % 196608) == (9, 0) and (b % 128, db % 128) == (69, 0)
            and (687+729*q) % 32 == 16 and (729*dq) % 32 == 0, "Q9 phases")
    require(b % 4 == 1 and db % 4 == 0
            and (81*((b-1)//4)+25) % 32 == 26 and (81*(db//4)) % 32 == 0,
            "Q9 neighbor guard")
    for side, clocks, end in (("X", (13, 10), (9173, 185752092672)),
                              ("Y", (33, 30), (1550, 31381059609))):
        for index, clock in zip(("a", "b"), clocks):
            name = index+side
            require(len(books[name][4]) == clock, f"Recorded Q9 clock: {name}")
            check_path(source, books, name, "(z:Nat)", f"({side}({index}z))",
                       base.from_index(side, definitions[index]), f"({end[0]}+{end[1]}*z)", end)
    require("theoremsourceTransfer(rem:Remaining0)(z:Nat):Transfer(bz):=by"
            "by_casesdirect:Base0Direct27.Direct(bz)" in source
            and "theoremtransferFamily(rem:Remaining0)(z:Nat):Transfer(az):=by"
            "exacttwoMeetings(aXz)(bXz)(aYz)(bYz)(sourceTransferremz)" in source,
            "Q9 consumes only the reduced residual and z")
    require(44721 == 3249+3456*12 and (44721-a) % da != 0, "Pending control outside Q9")
    print("Q9: four affine physical ledgers with clocks 13/10 and 33/30 and a smaller source.")


def check_scope(modules, audits):
    prefix = ("theoremconvergence_iff_exterior:(∀n:Nat,0<n→Convergesn)↔"
              "(∀i,i%2=1→Eligible0i→i%32≠15→¬Base0Direct27.Directi→"
              "¬Excludedi→i%128≠103→¬Base0K1FirstCut.Retiredi→¬Base0K1Q0.Removedi→"
              "¬Base0K1Q3.Removedi→¬Base0K1Q6.Removedi→¬Base0K1Direct17.Removedi→"
              "¬Base0K1L15.Removedi→¬Base0K1L15Odds.Removedi→¬Base0K1L15Even24.Removedi→"
              "¬CollatzResidualBase0Rank0K1L15Adaptive.Removedi→¬Base0K1L15Even12.Removedi→")
    exit_source = compact(modules[EXIT_INTEGRATION])
    require('localnotation"AdaptiveRemoved"=>CollatzResidualBase0Rank0K1L15Adaptive.Removed'
            in exit_source, "EXIT147 adaptive guard notation")
    exit_prefix = prefix.replace("CollatzResidualBase0Rank0K1L15Adaptive.Removed", "AdaptiveRemoved")
    require(exit_prefix+"¬Removedi→Transferi)" in exit_source, "EXIT147 residual guards")
    require(prefix+"¬CollatzResidualBase0Rank0K1L15Exit147.Removedi→¬Removedi→Transferi)"
            in compact(modules[FINAL]), "Q9 residual guards")
    checks = {
        EXIT: ("disjoint", "controlXBook", "controlYBook"),
        EXIT_INTEGRATION: ("convergence_iff_exterior", "fresh18758172939108191793"),
        Q9: ("sourceTransfer", "transferFamily", "fresh34353"),
        FINAL: ("convergence_iff_exterior", "fresh", "fresh34353", "pending44721"),
    }
    for module, theorems in checks.items():
        report = audits[ROOT / f"audit/Audit{module}.lean"]
        require(all(f"{module}.{theorem}" in report for theorem in theorems), f"Independent audit: {module}")
    print("Exterior guards and the audited EXIT147, fresh34353 and pending44721 declarations checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned Lean sources and rerun the independent audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = base.check_receipts(modules, external)
    data = base.read_json("data/physical.json")
    check_exit(modules, data["exit147"], data["exit147_control"])
    check_q9(modules, data["q9"])
    check_scope(modules, audits)
    if args.lean:
        base.rebuild(modules, audits)
