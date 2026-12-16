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

source = Path(__file__).with_name("CollatzResidualBase0W768.lean").read_text()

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


u, i, j, c = (508,768), (2034,3072), (1287,1944), (2778402,4194304)
k = (39116,59049)
replay(X(i), X(u), "EE", 0, 0)
replay(Y(i), X(j), "EOEEOEE", 2, 22)
replay(Y(j), k, "OEO", 2, 7)
replay(X(c), k, "EEEOEEOEOOEOEOEOEEOOEE", 9, 2496200)
replay(Y(c), Y(u), "EOEEEEEEEEEEEE", 1, 2)
require(859545*59049 - 12101*4194304 == 1)
require(859545*k[0] - 12101*c[0] == 519618)
require(affine(k,256,0) == affine(u,19683,14732))
require(affine(c,3,0) == affine(u,16384,12134))
require(affine((82,96),768,508) == (63484,73728))
for x,y in (i,j,c):
    require(y % 4 == 0 and x % 4 != 0)
    require(x > u[0] and y > u[1])
require(i[0]%8 == c[0]%8 == 2 and i[1]%8 == c[1]%8 == 0)
require(i[0]%3 == i[1]%3 == j[0]%3 == j[1]%3 == 0)
require(c[0]%3 == 0 and c[1]%3 == 1)
require(affine(j, 1, 1) == affine((161,243), 8, 0))
require((243*59)%1024 == 1 and (161+243*741)%1024 == 0)
require(gcd(3,1024)==1 and (82%3,82%2,741%2)==(1,0,1))
print('OK. Admissible parameters per period:',2*1023,'of',3*1024)
