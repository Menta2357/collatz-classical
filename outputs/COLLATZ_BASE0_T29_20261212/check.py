"""Exact affine replay of the three reused physical paths. The logical steps are in Lean."""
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

source = (Path(__file__).resolve().parent.parent / ("BASE0_W768_T11" if Path(__file__).resolve().parent.name.startswith("BASE0_") else "COLLATZ_BASE0_T11_20261212") / "CollatzResidualBase0T11.lean").read_text()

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



t = (29,729)
p = (431990,10616832)
a = affine(t,4194304,2778402)
b = affine(p,72,24)
v = affine(p,256,87)
require(a==affine(p,288,98))
require(affine(b,4,2) == a)
require(affine(v,9,9) == affine(a,8,8))
require(a[0]%27==26 and a[1]%27==0)
require(all(x%24==0 for x in b))
require(v[0]%16==7 and v[1]%16==0)
require(v[0]%81==65 and v[1]%81==0)
replay(X(a),X(b),"EE",0,0)
replay(X(v),Y(b),"OOOEO",4,73)
replay(Y(v),Y(a),"OEO",2,7)
require(508+768*t[0]==22780 and gcd(t[1],1024)==1)
print("OK. New classes per 729*1024 parameters:",1023)
