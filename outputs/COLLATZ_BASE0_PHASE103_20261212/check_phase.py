"""Forward check of the six paths, for intercepts and slopes. No trajectory scan."""
from pathlib import Path
import json
from math import gcd

root = Path(__file__).resolve().parent
book = json.loads((root / "libros.json").read_text())
lean = (root / "Base0Phase103.lean").read_text()


def require(value):
    if not value:
        raise ValueError("arithmetic or word mismatch")


def affine(u, a=1, b=0):
    return u[0]*a+b, u[1]*a


def X(u):
    return affine(u, 3, 2)


def Y(u):
    return affine(u, 27, 20)


t = (3692, 4096)
w = affine(t, 73728, 63484)
q = affine(t, 729, 627)
d = (7887, 8748)
v = (12936651, 14348907)
i = (34033404, 37748736)
s = (76575161, 84934656)
require(affine(t, 2187, 1884) == affine(d, 1024))
require(affine(v, 4, 3) == affine(d, 6561))
require(d[0] % 4 == 3 and d[1] % 4 == 0)
require(affine(i, 8, 28) == w)
require(affine(s, 4) == affine(i, 9, 8))
require(t[0] + t[1]*25500 == 104451692 and t[1]*65536 == 2**28)
require((v[0]+1+v[1]*25500, v[1]*65536) == (2**15*11166689, 2**15*28697814))
for u in (i, q):
    require(all(0 < a < b for a,b in zip(u,w)))
    require((u[0]-63484) % gcd(u[1], 73728) != 0)
    require((u[0]+1)%gcd(u[1],3) != 0 and (u[0]+1)%gcd(u[1],8192) != 0)
require(i[0]%4 == 0 and (9*(i[0]//4)+1)%64 == 56 and q[0]%4 == 3)
pairs = [(X(w),X(v)), (s,X(v)), (X(i),s), (Y(i),Y(v)), (X(q),Y(v)), (Y(w),Y(q))]
for rec, (start, end) in zip(book["edges"], pairs, strict=True):
    word = rec["word"]
    require('"'+word+'"' in lean)
    x, slope = start
    o = b = 0
    for step, letter in enumerate(word,1):
        require(letter in "EO" and slope%2 == 0 and x%2 == (letter=="O"))
        if letter == "O":
            x, slope = 3*x+1, 3*slope
            o, b = o+1, 3*b+2**(step-1)
        x, slope = x//2, slope//2
        require(affine(start, 3**o, b) == (2**step*x, 2**step*slope))
    require((x,slope)==end and (step,o,b)==(rec["n"],rec["odd"],rec["add"]))
    for label, point in (("start",start), ("end",end)):
        require(rec[label] == [point[0]+25500*point[1], 65536*point[1]])
    print(rec["name"], step, o, b, "OK")
print("Full affine phase and exact-reserve specialization OK")
