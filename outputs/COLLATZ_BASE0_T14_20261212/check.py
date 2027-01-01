"""Exact affine replay of the seven new physical paths. The logical steps are in Lean."""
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

source = Path(__file__).with_name("CollatzResidualBase0T14.lean").read_text()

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
    return affine(q,9,5)

def c(q):
    return affine(t(q),4194304,2778402)

def b(q):
    return affine(q,9437184,5937480)

base = (0,1)
require(affine(b(base),4,2) == c(base))
require(all(x%24==0 for x in b(base)))
require(508+768*14==11260)
replay(X(c(base)),X(b(base)),"EE",0,0)
allowed = set()
for i, v, phase, left, right in (
        (1,(291549196,536870912),12,("EOOEEOOEO",5,1006),("EEEOOEO",3,184)),
        (2,(235253083,268435456),27,("OOEEOOEO",5,503),("OEEOEO",3,65)),
        (0,(1801475618,8589934592),2,("EEEOEEOEEOOEO",5,14152),("EOEEEEEEOEO",3,1810))):
    q = (i,3)
    require(v[0]%32==phase and v[1]%32==0 and phase!=508%32)
    replay(X(v),Y(b(q)),*left)
    replay(Y(v),Y(c(q)),*right)
    for k in (0,1,2):
        j=3*k+i
        good=(v[0]+v[1]*k+1)%3!=0
        require(good == (j not in (0,5,7)))
        if good:
            allowed.add(5+9*j)
require(allowed=={14,23,32,41,59,77})
require(gcd(81,1024)==1)
print("OK. New classes per 81*1024 parameters:",len(allowed)*1023)
