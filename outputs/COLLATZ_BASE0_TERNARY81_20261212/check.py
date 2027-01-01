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

source = Path(__file__).with_name("CollatzResidualBase0Ternary81.lean").read_text()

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



t = (2,81)
u = affine(t,768,508)
c = affine(t,4194304,2778402)
b = (2791752,84934656)
v = (70586536,2147483648)
require(u == (2044,62208))
require(t[0] % 3 == 2 and t[1] % 3 == 0)
require(c[0] % 3 == 2 and c[1] % 3 == 0)
require((u[0] % 8, u[1] % 8) == (4,0))
for a,d in (b,v):
    require(a % 8 == d % 8 == 0 and a > u[0] and d > u[1])
require(b[0] % 3 == b[1] % 3 == 0)
require(v[0] % 3 == 1 and v[1] % 3 == 2)
require(gcd(81,1024)==1)
replay(X(c),X(b),"EE",0,0)
replay(X(v),Y(b),"EOEEOOOOOEE",6,3862)
replay(Y(v),Y(c),"EEOOEEOEO",4,628)
print('OK. Disjoint addition per 243*1024 parameters:', 2*1023)
