"""Exact affine replay of three shortcut paths. Coefficients represent b + a*m."""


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


a = (308, 1296)
v = (4386, 18432)
terminal = (521, 2187)
replay(image(3, 2, v), "EEEOEEO", (7, 2, 88), image(3, 2, a))
replay(image(27, 20, a), "EEEE", (4, 0, 0), terminal)
replay(image(27, 20, v), "EOEEEEEEEEO", (11, 2, 1030), terminal)
require((v[0] % 32, v[1] % 32, (v[0]+1) % 3, v[1] % 3) == (2, 0, 1, 0), "v")
require(image(4, -2, (1097, 4608)) == v, "rank two")
require(image(324, 308, (0, 4)) == a, "rank one")
require(image(a[1], a[0], (77, 2048)) == (100100, 2654208), "D2-379")
require(image(4, 0, (77, 2048)) == (308, 8192), "D2-379 parameter")
require((a[0] % 16, a[1] % 16) == (4, 0), "a")
require(956 % 16 == 12 and 1296 % 16 == 0, "family 956")
require(8192//4 - 1 == 2047, "S4 phases")
require(2047 + 127 * (8192//512) == 4079 == 8192//2 - 16 - 1, "joint net phases")
print("S4: three affine paths, clocks, costs, and D2-379 overlap OK.")
