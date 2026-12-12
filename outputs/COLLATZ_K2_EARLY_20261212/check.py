"""Exact affine replay of four shortcut paths. Coefficients represent b + a*p."""


def require(ok, label):
    if not ok:
        raise SystemExit(label)


def replay(start, word, book, end):
    b, a = start
    cost = odd = 0
    for i, symbol in enumerate(word):
        require(a % 2 == 0 and symbol == ("O" if b % 2 else "E"), (word, i))
        if symbol == "O":
            b, a = 3*b + 1, 3*a
            cost = 3*cost + 2**i
            odd += 1
        b, a = b//2, a//2
        require(2**(i+1)*b == 3**odd*start[0] + cost, "constant")
        require(2**(i+1)*a == 3**odd*start[1], "slope")
    require((len(word), odd, cost) == book and (b, a) == end, word)


def image(c, offset, index):
    return c*index[0] + offset, c*index[1]


a = (632, 20736)
v = (843, 27648)
replay(image(3, 2, a), "EO", (2, 1, 2), (1424, 46656))
replay(image(3, 2, v), "OOEE", (4, 2, 5), (1424, 46656))
replay(image(27, 20, a), "EEOOOOEO", (8, 5, 908), (16220, 531441))
replay(image(27, 20, v), "OEEOOOOOEE", (10, 6, 1931), (16220, 531441))
require((v[0] % 32, v[1] % 32, (v[0]+1) % 3, v[1] % 3) == (11, 0, 1, 0), "v")
require(image(a[1], a[0], (18, 27648)) == (373880, 573308928), "origin")
r26 = 205275297879832349
require([x % 4096 for x in (16, 1245, 3293, r26)] == [16, 1245, 3293, 1821], "overlaps")
r25 = 7437170461 + 2**34*8
require(r25 % 4096 == 1821 and (r25 - r26) % 2**34 != 0, "R25")
print("Four affine paths, clocks, costs and residue checks OK.")
