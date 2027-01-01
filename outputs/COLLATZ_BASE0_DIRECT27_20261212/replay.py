"""Reproduce the two affine witnesses per prefix and length, from X and Y.

Run with python3 -IB replay.py. Only the two recorded lengths are read.
The offset and slope are advanced together. No assertion relies on sampling.
"""
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).parent


def require(test, *args):
    if not test:
        raise ValueError(args)


def endpoint(start, slope, word):
    x, dx, odd, cost = start, slope, 0, 0
    for i, step in enumerate(word):
        require(dx % 2 == 0, "variable parity", start, step, i)
        require(step == ("O" if x % 2 else "E"), "wrong parity", start, step, i)
        if step == "O":
            x, dx, odd, cost = 3*x+1, 3*dx, odd+1, 3*cost+2**i
        x, dx = x//2, dx//2
    require((x << len(word)) == 3**odd * start + cost, "book", start)
    require((dx << len(word)) == 3**odd * slope, "slope", slope)
    return x, dx, odd, cost


def verify(h):
    data = (ROOT / f"DIRECT_H{h}.log").read_text().splitlines()[4:]
    table = (ROOT / "prefixes.txt").read_text().splitlines()
    require(len(table) == len(data) == 27, "table size")
    total, paths = Fraction(), 0
    for row, record in zip(table, data):
        k, a0, orient, wx, bx, wy, by, s, b = row.split()
        k, a0, s, b = map(int, (k, a0, s, b))
        length, key, a, da, q, dq, z, dz = map(int, record.split())
        require((length, key, a, da) == (h, a0, a0 + (q << k), dq << k), "origin", a0)
        require(dq == 3*(1 << (h+2)) and (a+1)%3 != 0, "guard", a0)
        require(orient in ("N","R"), "orientation", a0)
        # Generate the other admissible lift algebraically in the same modulus.
        index_step, q_step = da//3, dq//3
        forbidden = (-(a+1)*pow(index_step, -1, 3))%3
        require(forbidden in (1, 2), "excluded lift", a0)
        for lift in (0, 3-forbidden):
            param = (q + lift*q_step) % dq
            i = a0 + (param << k)
            c, rem = divmod(s + 1 + b*param, 1 << h)
            d = c * 3**h
            require(not rem and c%2 == 1 and d%4 == 3 and (i+1)%3, "direct", i)
            target = (3*d-1)//4
            if not lift:
                require(i == a and z == target, "record", i)
            for f, g, word, book, small in (
                (3, 2, wx, bx, orient=="R"), (27, 20, wy, by, orient=="N")
            ):
                prefix_odd, add = map(int, book.split(","))
                suffix = "O"*h + ("EO" if small else "EE")
                result = endpoint(f*i+g, f*da, word+suffix)
                l = h + int(small)
                cost = 3**l * add + (1 << k)*(3**l - (1 << h))
                require(result == (target, dz, prefix_odd+l, cost), "composition", i, result)
                paths += 1
            total += Fraction(1, da)
    require(total == Fraction(31,768) / (1 << (h+1)), "count", h, total)
    print(f"h={h}: {paths} physical affine paths, {paths//2} meetings. PASS.")


def guard_difference():
    """Widths in index space. For the infinite sum see ADMISION.md."""
    data = [row.split() for row in (ROOT/"prefixes.txt").read_text().splitlines()]
    width = sum(Fraction(1, 1 << int(row[0])) for row in data)
    require(len(data) == 27 and width == Fraction(124, 1024), "prefix widths")
    require(all(int(row[0]) >= 5 and int(row[1])%32 not in (6,15,28)
                for row in data), "outside, support, or control")
    direct, exterior = width / 3, Fraction(2, 96)
    require(direct + exterior == Fraction(47, 768), "combined guards")
    print("Index widths only:", direct, "+", exterior, "=", direct + exterior)


if __name__ == "__main__":
    guard_difference()
    for length in (0,30):
        verify(length)
