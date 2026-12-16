"""Replay both coefficients of each shortcut path from the Lean statements."""
from collections import defaultdict
from pathlib import Path
import re
from math import gcd

root = Path(__file__).resolve().parent


def check(module, expected):
    source = (root / (module + ".lean")).read_text()
    linear = {var: (int(c), int(m)) for var, c, m in re.findall(
        r"^def (\w+) \([jts] : Nat\) := (\d+) *\+ *(\d+) *\* *[jts]$", source, re.M)}
    paths = re.findall(
        r'Path \(([XY]) \((\w+) [jt]\)\) (\d+) \((\w+) [jt]\) (\d+) (\d+) "([EO]+)"', source)
    meets = defaultdict(set)
    if len(paths) != expected:
        raise ValueError(f"{module}: expected {expected} paths, found {len(paths)}")
    for arm, index, clock, target, odds, cost, word in paths:
        c, m = linear[index]
        x, y = (3*c+2, 3*m) if arm == "X" else (27*c+20, 27*m)
        u, v = x, y
        o = b = 0
        for k, symbol in enumerate(word):
            if v % 2 or u % 2 != int(symbol == "O"):
                raise ValueError((index, arm, k, "parity"))
            if symbol == "O":
                u, v = 3*u+1, 3*v
                o, b = o+1, 3*b+2**k
            u, v = u//2, v//2
        if (len(word), o, b) != (int(clock), int(odds), int(cost)):
            raise ValueError((index, arm, "book"))
        if (u, v) != linear[target] or (u << len(word), v << len(word)) != (3**o*x+b, 3**o*y):
            raise ValueError((index, arm, "endpoint"))
        meets[target].add(index+arm)
    if len(meets)*2 != expected or any(len(pair) != 2 for pair in meets.values()):
        raise ValueError("Unpaired paths")
    if expected == 14:
        bridge = ["aX"] + [arm for i in range(1, 7) for arm in (f"u{i}X", f"u{i}Y")] + ["aY"]
        for i in range(7):
            if meets[f"terminal{i}"] != set(bridge[2*i:2*i+2]):
                raise ValueError(f"Unexpected link at terminal {i}")
        for i in range(1, 7):
            c, m = linear[f"u{i}"]
            if m % 32 or c % 32 in (6, 15, 28) or (84 - c) % gcd(m, 128) == 0:
                raise ValueError(f"Unexpected phase of auxiliary {i}")
    print(f"{module}: {expected} affine paths, {len(meets)} meetings OK")


check("Base0SeventyThree", 20)
check("CollatzResidualBase0Full70", 14)
