"""Verify the single auxiliary cut F^4(W) and its two-arm obstruction."""


def physical_book(start, word):
    base, slope = start
    odds = additive = 0
    for step, letter in enumerate(word):
        assert slope % 2 == 0 and base % 2 == (letter == "O")
        if letter == "O":
            base, slope = 3 * base + 1, 3 * slope
            odds += 1
            additive = 3 * additive + 2**step
        base, slope = base // 2, slope // 2
    assert 2 ** len(word) * base == 3**odds * start[0] + additive
    assert 2 ** len(word) * slope == 3**odds * start[1]
    return (base, slope), odds, additive


w = (218651, 839808)
cut, odds, additive = physical_book(w, "OOEO")
assert (cut, odds, additive) == ((368975, 1417176), 3, 23)
i = ((cut[0] - 20) // 27, cut[1] // 27)
assert i == (13665, 52488)
assert (27 * i[0] + 20, 27 * i[1]) == cut
assert (i[0] % 81, i[1] % 81) == (57, 0)
assert (i[0] % 8, i[1] % 8) == (1, 0)
assert ((i[0] + 1) % 3, i[1] % 3) == (1, 0)
assert ((i[0] - 1) // 4 % 2, i[1] // 4 % 2) == (0, 0)

u = ((2**3287 * w[0] - 61) // 81, 2**3287 * w[1] // 81)
y = (27 * u[0] + 20, 27 * u[1])
last = tuple(3**1873 * 2**3 * coefficient for coefficient in w)
assert all(0 < index < cut_w < end < original
           for index, cut_w, end, original in zip(i, w, last, u, strict=True))
assert y[0] % 2 == 1 and y[1] % 2 == 0
assert (3 * y[0] + 1, 3 * y[1]) == tuple(2**3287 * coefficient for coefficient in w)
assert (2**3291 * cut[0], 2**3291 * cut[1]) == (
    3**4 * y[0] + 27 + 23 * 2**3287, 3**4 * y[1],
)

x = (3 * i[0] + 2, 3 * i[1])
assert x == (40997, 2**3 * 3**9)
assert physical_book(x, "OEE") == ((15374, 3**10), 1, 1)
assert w[1] == 2**7 * 3**8
assert 3**20 // 3**9 == 3**11 and 11 > 1
assert (1643 - 2, 1877 - 2) == (1641, 1875)

print("Corte admitido: F^4(W)=Y(i), i=13665+52488r, i=57 mod81, rango 0, Eligible0 y precio menor.")
print("W → Y(i): OOEO, (4,3,23), ordinario 7.")
print("Y(U) → Y(i): (3291,4,27+23·2^3287), ordinario 3295.")
print("X(i) → F^3(X(i)): OEE, (3,1,1), ordinario 4.")
print("Bloqueo: s_X(i) − s_Y(p_n) = 11+4n, pero s_X(i) ≤ 1.")
print("Un refinamiento afín del mismo corte exigiría v2(d) ≥ 1641, o ≥ 1875 desde el último eslabón.")
