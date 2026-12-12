"""One affine pair, all z >= 0. No trajectory search."""
from math import gcd


def require(ok):
    if not ok:
        raise ValueError("certificate mismatch")


def affine(r, a, b):
    return r[0]*a+b, r[1]*a


def path(start, word, odds, cost):
    p, o, b = start, 0, 0
    for j, letter in enumerate(word):
        require(p[1] % 2 == 0 and letter == "EO"[p[0] % 2])
        if letter == "O":
            p = affine(p, 3, 1)
            o += 1
            b = 3*b + 2**j
        p = p[0]//2, p[1]//2
        require(affine(p, 2**(j+1), 0) == affine(start, 3**o, b))
    require((o, b) == (odds, cost))
    return p


t = 6764, 8192
q = 602, 729
w = affine(t, 73728, 63484)
c = affine(q, 393216, -9)
require(affine(t, 2187, 1884) == affine(q, 3*8192, 0))
require(c == (236716023, 286654464))
require(tuple(x-y for x, y in zip(w, c)) == (262043653, 317325312))
for modulus, forbidden in [(3, -1), (8192, -1), (73728, 63484)]:
    require((c[0]-forbidden) % gcd(c[1], modulus) != 0)
require(c[0] % 4 == 3 and c[1] % 4 == 0)
require(affine(c, 3, 2) == (710148071, 859963392))
left = path(affine(w, 27, 20), "EEEOEEEEOOOEE" + "OEO"*4, 12, 174682840)
right = path(affine(c, 27, 20), "OEOEOOEEEOEEOOEE", 7, 28949)
require(left == right == affine(q, 2*3**11, -7) == (213284981, 258280326))
print("PASS: 25/16, both affine paths, price, rank and eligibility. Entry still required.")
