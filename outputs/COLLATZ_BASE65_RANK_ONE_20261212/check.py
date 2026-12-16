"""Reproduce the two odd selectors by affine propagation, without orbit searches.

The applicability of Remaining0 and the overlap with the old filters require
the Lean proofs. This script checks the books and the arithmetic of the count.
"""
from fractions import Fraction


def check(condition, message):
    if not condition:
        raise ValueError(message)


def path(index, arm, word, expected):
    a, b = index
    c, r = {"X": (3, 2), "Y": (27, 20)}[arm]
    x, y = origin, slope = c * a + r, c * b
    cost = odd = 0
    for i, step in enumerate(word):
        check(y % 2 == 0 and step == ("O" if x % 2 else "E"), (arm, word, i))
        if step == "O":
            x, y = 3 * x + 1, 3 * y
            cost, odd = 3 * cost + 2**i, odd + 1
        x, y = x // 2, y // 2
    check((len(word), odd, cost) == expected, (word, expected))
    check(2**len(word) * x == 3**odd * origin + cost, word)
    check(2**len(word) * y == 3**odd * slope, word)
    return x, y


def phase(residue, u, v, books):
    a = 308 + 324 * residue, 1296
    arms = ((a, "X"), (u, "X"), (u, "Y"), (v, "X"), (v, "Y"), (a, "Y"))
    for i, (left, right, terminal) in enumerate(books):
        check(path(*arms[2 * i], *left) == terminal, (residue, i, "left"))
        check(path(*arms[2 * i + 1], *right) == terminal, (residue, i, "right"))
    print("s =", residue, "mod 4, three affine meetings verified")


if __name__ == "__main__":
    phase(1, (36000, 73728), (15187, 31104), [
        (("EO", (2, 1, 2)), ("EOEOEEEEOEE", (11, 3, 298)), (1424, 2916)),
        (("EEOEEOOOEE", (10, 4, 716)), ("OOEO", (4, 3, 23)), (76889, 157464)),
        (("OEEEEEE", (7, 1, 1)), ("EEOO", (4, 2, 20)), (9611, 19683)),
    ])
    phase(3, (18214, 18432), (3108642, 3145728), [
        (("EO", (2, 1, 2)), ("EEOEEOOEE", (9, 3, 196)), (2882, 2916)),
        (("", (0, 0, 0)), ("EEEOEEOEO", (9, 3, 520)), (491798, 497664)),
        (("EOEEEEEEEOEEEEEO", (16, 3, 34322)), ("", (0, 0, 0)), (34580, 34992)),
    ])
    # Under the corresponding Lean overlap statements these are disjoint.
    odd_new = Fraction(1, 2) - Fraction(1, 64)
    even_new = Fraction(127, 512) + Fraction(2047, 8192)
    previous = Fraction(1, 64) + Fraction(1, 512) + Fraction(1, 8192)
    check(odd_new + even_new + previous == 1, "accounting")
    print("Rank-one s only, mod 8192. Odd new, even new, prior:",
          *(8192 * x for x in (odd_new, even_new, previous)))
