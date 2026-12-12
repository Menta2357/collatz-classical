"""Affine verification for every z >= 0. No sampling. The rank induction is in Lean."""
from pathlib import Path
from math import gcd


def require(test):
    if not test:
        raise ValueError("certificate mismatch")


def f(x, a, b):
    return (a*x[0]+b, a*x[1])


source = Path(__file__).with_name("CollatzResidualBase0Historical620.lean").read_text()


def path(start, end, word, odds, cost):
    require('"'+word+'"' in source)
    x, o, b = start, 0, 0
    for j, letter in enumerate(word):
        require(x[1] % 2 == 0 and letter == "EO"[x[0] % 2])
        if letter == "O":
            x = f(x, 3, 1)
            o, b = o+1, 3*b+2**j
        x = tuple(p//2 for p in x)
        require(f(x, 2**(j+1), 0) == f(start, 3**o, b))
    require((x, o, b) == (end, odds, cost))
    print("OK", word, len(word), odds, cost, end)


def X(x):
    return f(x, 3, 2)


def Y(x):
    return f(x, 27, 20)


t = (6764, 8192)
q = (602, 729)
w = f(t, 73728, 63484)
i = f(q, 62208, -2)
c = f(q, 393216, -9)
u = f(q, 46656, -1)
k = f(q, 2*3**11, -7)
require(f(t, 2187, 1884) == f(q, 3*8192, 0))
require(f(i, 1, 2) == f(q, 256*243, 0))
for r, phase in [(i, 2), (c, 3)]:
    require(all(0 < a < b for a,b in zip(r, w)))
    require(r[0] % 4 == phase and r[1] % 4 == 0)
    for m, target in [(3, -1), (8192, -1), (73728, 63484)]:
        require((r[0]-target) % gcd(m, r[1]) != 0)
path(X(w), u, "EOOEOOEOOEOEEEOEEEEO", 9, 641246)
path(X(i), u, "EE", 0, 0)
path(X(c), Y(i), "OOOEOOOEE", 6, 817)
path(Y(w), k, "EEEOEEEEOOOEE"+"OEO"*4, 12, 174682840)
path(Y(c), k, "OEOEOOEEEOEEOOEE", 7, 28949)
