"""Exact affine replay of the five physical paths. The logical steps are in Lean."""
from pathlib import Path
from math import gcd

def require(test):
    if not test:
        raise ValueError("certificate mismatch")

def affine(x, a, b):
    return (a*x[0] + b, a*x[1])

def X(x):
    return affine(x, 3, 2)

def Y(x):
    return affine(x, 27, 20)

source = Path(__file__).with_name("CollatzResidualBase0WholeW.lean").read_text()

def replay(start, end, word, odds, cost):
    require('"'+word+'"' in source)
    x, o, b = start, 0, 0
    for n, letter in enumerate(word):
        require(x[1] % 2 == 0 and letter == "EO"[x[0] % 2])
        if letter == "O":
            x = affine(x, 3, 1)
            o, b = o+1, 3*b+2**n
        x = tuple(p//2 for p in x)
        require(affine(x, 2**(n+1), 0) == affine(start, 3**o, b))
    require((x, o, b) == (end, odds, cost))
    # Independently reconstruct every predecessor from the terminal.
    for letter in reversed(word):
        x = affine(x, 2, 0)
        if letter == "O":
            x = affine(x, 1, -1)
            require(all(p % 3 == 0 for p in x))
            x = tuple(p//3 for p in x)
        require(x[0] > 0 and x[1] % 2 == 0 and letter == "EO"[x[0] % 2])
    require(x == start)
    print("OK", word, (len(word), odds, cost), end)

w, i, j, c = (63484,73728), (253938,294912), (160695,186624), (346711330,402653184)
k = (4881134,5668704)
for a,b in (i,j,c):
    require(a > w[0] and b > w[1])
    require((a % 8 == 2 and b % 8 == 0) or (a % 16 == 7 and b % 16 == 0))
    for m, target in [(3,-1),(8192,-1),(73728,63484)]:
        require((a-target) % gcd(m,b) != 0)
replay(X(i), X(w), "EE", 0, 0)
replay(Y(i), X(j), "EOEEOEE", 2, 22)
replay(Y(j), k, "OEO", 2, 7)
replay(X(c), k, "EEEOEEOEOOEOEOEOEEOOEE", 9, 2496200)
replay(Y(c), Y(w), "EOEEEEEEEEEEEE", 1, 2)
