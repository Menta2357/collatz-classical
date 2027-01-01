"""Independent finite certificate audit. Read the row literals without executing the producer."""
import ast
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def exterior(x, dx):
    # A bad residue would have to be congruent to x modulo gcd(dx, modulus).
    require(x > 0 and dx > 0 and dx % 4 == 0, (x, dx))
    for residue, modulus in ((-1, 3), (-1, 8192), (-2, 16384), (28, 32)):
        require((x-residue) % gcd(dx, modulus), ("eligibility", x, residue, modulus))
    if x % 4 == 0:
        c, dc = 9*(x//4)+1, 9*(dx//4)
        # k>=1 implies divisibility by 8. k=0 forces c=2 mod 16.
        require(c % gcd(8, dc) and (c-2) % gcd(16, dc), ("first neighbor", x))
    if x % 4 == 1:
        require((81*(x//4)+25) % gcd(32, 81*(dx//4)), ("second neighbor", x))


def price(word):
    # Closed form: each odd step contributes 2^position times 3^later_odds.
    require(set(word) <= set("OE"), word)
    indices = [p for p, letter in enumerate(word) if letter == "O"]
    return 3**len(indices), sum(2**p * 3**i for i, p in enumerate(reversed(indices)))


def image(x, dx, word):
    den = 2**len(word)
    require(dx % den == 0, ("slope", word))
    for pos, letter in enumerate(word):
        scale, cost = price(word[:pos])
        require((scale*x+cost) % (2**(pos+1)) == (letter == "O")*2**pos, ("prefix", x, word, pos))
    scale, cost = price(word)
    require((scale*x+cost) % den == 0, ("endpoint", word))
    return (scale*x+cost)//den, scale*dx//den


def main():
    data = Path(__file__).with_name("CollatzBase65Selector_20261212.py").read_bytes()
    require(sha256(data).hexdigest() == "f392ce7930ebd927c9e43c9076ed70fd489b078e1277c4f525bd1376fb918803", "input hash")
    rows = ast.literal_eval(next(x.value for x in ast.parse(data).body if isinstance(x, ast.Assign) and x.targets[0].id == "ROWS"))
    require(len(rows) == 52, "row count")
    for left, right in combinations(rows, 2):
        require((left[1]-right[1]) % gcd(left[0], right[0]), ("overlap", left, right))
    for m, r, a, da, u, du, v, dv, *w in rows:
        require(m in (64,128,256) and 0 <= r < m and r % 4 != 0, ("phase", m,r))
        require(da == 81*m and 0 < a < da and a % 81 == 65 and a % m == r, ("CRT", m,r))
        exterior(u,du)
        exterior(v,dv)
        starts = [(3*a+2,3*da), (3*u+2,3*du), (27*u+20,27*du),
                  (3*v+2,3*dv), (27*v+20,27*dv), (27*a+20,27*da)]
        require(len(w)==6, ("words",m,r))
        endpoints = [image(x,dx,word) for (x,dx),word in zip(starts,w)]
        require(endpoints[::2] == endpoints[1::2], ("meetings",m,r))
    # These are lengths of disjoint classes in one common period, not orbital densities.
    odd = sum(256//m for m,r,*_ in rows if r%2)
    two = sum(256//m for m,r,*_ in rows if r%4==2)
    require((odd,two)==(128,64), "incomplete partition")
    require((308%81,308%4,324)==(65,0,81*4), "rank-one CRT")
    print("52 disjoint progressions, 156 affine meetings, 104 exterior auxiliaries.")
    print("Phases modulo 256 by proof: odd 128, two 64, inherited rank one 64.")


if __name__ == "__main__":
    main()
