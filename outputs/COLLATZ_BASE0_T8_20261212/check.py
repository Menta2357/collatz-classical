"""Exact affine replay of the five new physical paths. The logical steps are in Lean."""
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

source = Path(__file__).with_name("CollatzResidualBase0T8.lean").read_text()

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



def t(q):
    return affine(q,9,8)

def c(q):
    return affine(t(q),4194304,2778402)

def b(q):
    return affine(q,9437184,9083208)

base = (0,1)
require(affine(t(base),768,508)==(6652,6912))
require(t(base)[0]%9 not in (2,5) and t(base)[1]%9==0)
require(c(base)[0]%3==2 and c(base)[1]%3==0)
require(affine(b(base),4,2) == c(base))
require(all(x%24==0 for x in b(base)))
replay(X(c(base)),X(b(base)),"EE",0,0)
q = (0,3)
v = (1033467298,3221225472)
require(v[0]%8==2 and v[0]%3==1 and v[1]%24==0)
replay(X(v),Y(b(q)),"EEEOEEOOEO",4,1688)
replay(Y(v),Y(c(q)),"EOEEEEEO",2,134)
q = (1,1)
v = (526802280,268435456)
require(v[0]%8==v[1]%8==v[0]%3==0 and v[1]%3==1)
# Here q = 1+z. Only z = 2 mod 3 has an inadmissible v.
require(all(((v[0]+v[1]*z+1)%3==0) == ((z+1)%3==0) for z in (0,1,2)))
replay(X(v),Y(b(q)),"EOEEOOEO",4,422)
replay(Y(v),Y(c(q)),"EEOOEE",2,20)
require(gcd(9,1024)==1)
print("OK. New classes per 9*1024 parameters:",1023)
