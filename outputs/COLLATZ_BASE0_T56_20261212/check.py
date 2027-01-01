"""Exact affine replay of the three new physical paths. The logical steps are in Lean."""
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

source = Path(__file__).with_name("CollatzResidualBase0T56.lean").read_text()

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

a = (1538,2592)
b = (384,648)
v = (1215,2048)
require(affine(b,4,2) == a)
require(affine(v,81,81) == affine(a,64,64))
require(a[0]%32 == 2 and a[1]%32==0 and (a[0]+1)%81==a[1]%81==0)
require(all(x%24==0 for x in b))
require(v[0]%128==63 and v[1]%128==0)
replay(X(a),X(b),"EE",0,0)
replay(X(v),Y(b),"OOOOOOEE",6,665)
replay(Y(v),Y(a),"OEOOEO",4,119)
t = (56,81)
require(affine(t,4194304,2778402)==affine((91689,131072),2592,1538))
require(508+768*t[0]==43516)
for q in range(3):
    p = 91689+131072*q
    require(((v[0]+v[1]*p+1)%3==0)==(q==2))
    require(((a[0]+a[1]*p+1)%243==0)==(q==2))
require(gcd(243,1024)==1)
print("OK. New classes per 243*1024 parameters:",2*1023)
