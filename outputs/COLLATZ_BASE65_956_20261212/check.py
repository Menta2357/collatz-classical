"""Exact affine replay of four shortcut paths. Coefficients represent b + a*j."""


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


a = (956, 1296)
v = (1275, 1728)
replay(image(3, 2, a), "EO", (2, 1, 2), (2153, 2916))
replay(image(3, 2, v), "OOEE", (4, 2, 5), (2153, 2916))
replay(image(27, 20, a), "EEEO", (4, 1, 8), (4844, 6561))
replay(image(27, 20, v), "OEEOEE", (6, 2, 11), (4844, 6561))
require((v[0] % 32, v[1] % 32, (v[0]+1) % 3, v[1] % 3) == (27, 0, 1, 0), "v")
require(image(324, 308, (2, 4)) == a, "rank one")
require(image(a[1], a[0], (23, 128)) == (30764, 165888), "D2-151")
require(image(4, 2, (23, 128)) == (94, 512), "D2-151 parameter")
require((a[0] % 16, a[1] % 16) == (12, 0), "a")
require(632 % 16 == 8 and 20736 % 16 == 0, "K2")
require(512//4 - 1 == 127, "net phase count")
print("Family 956: four affine paths, clocks, costs and D2-151 overlap OK.")
