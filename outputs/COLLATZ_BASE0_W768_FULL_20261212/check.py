"""Exact affine audit of the fixed physical books; no trajectory sweep."""


def aff(a, b, x):
    return a * x[0] + b, a * x[1]


def path(source, target, word, odds, cost):
    a, d = source
    b = o = 0
    for clock, letter in enumerate(word):
        assert a > 0 and d >= 0 and d % 2 == 0
        assert letter == ('O' if a % 2 else 'E')
        if letter == 'O':
            a, d = 3 * a + 1, 3 * d
            b, o = 3 * b + 2**clock, o + 1
        a, d = a // 2, d // 2
    assert (a, d) == target
    assert (o, b) == (odds, cost)
    assert 2**len(word) * target[0] == 3**o * source[0] + b
    assert 2**len(word) * target[1] == 3**o * source[1]


u = (508, 768)
i = (2034, 3072)
j = (1287, 1944)
c = (2778402, 4194304)
K = (39116, 59049)
X = lambda x: aff(3, 2, x)
Y = lambda x: aff(27, 20, x)

# Five unchanged books, all starting from the same t.
for source, target, word, odd, cost in [
    (X(i), X(u), 'EE', 0, 0),
    (Y(i), X(j), 'EOEEOEE', 2, 22),
    (Y(j), K, 'OEO', 2, 7),
    (X(c), K, 'EEEOEEOEOOEOEOEOEEOOEE', 9, 2496200),
    (Y(c), Y(u), 'EOEEEEEEEEEEEE', 1, 2),
]:
    path(source, target, word, odd, cost)

# Exceptional j at t = 741 + 1024s.
jj = (1441791, 1990656)
vj = (10498807266, 14495514624)
Aj = (6488063, 8957952)
Bj = (43794425, 60466176)
for source, target, word, odd, cost in [
    (X(jj), Aj, 'O', 1, 1),
    (X(vj), Aj, 'EEEOEEEEOEEEOEEEE', 3, 4936),
    (Y(jj), Bj, 'OEO', 2, 7),
    (Y(vj), Bj, 'EOEEEEOOEEOEEEEEEEE', 4, 2038),
]:
    path(source, target, word, odd, cost)

# Order one, and the certified parent books at orders two and four.
a1, v1, A1, B1 = (98, 192), (32, 64), (74, 144), (125, 243)
for source, target, word, odd, cost in [
    (X(a1), A1, 'EE', 0, 0),
    (X(v1), A1, 'EO', 1, 2),
    (Y(a1), B1, 'EOEEEE', 1, 2),
    (Y(v1), B1, 'EEOEEO', 2, 44),
    (X((98, 288)), X((24, 72)), 'EE', 0, 0),
    (X((87, 256)), Y((24, 72)), 'OOOEO', 4, 73),
    (Y((87, 256)), Y((98, 288)), 'OEO', 2, 7),
    (X((1538, 2592)), X((384, 648)), 'EE', 0, 0),
    (X((1215, 2048)), Y((384, 648)), 'OOOOOOEE', 6, 665),
    (Y((1215, 2048)), Y((1538, 2592)), 'OEOOEO', 4, 119),
]:
    path(source, target, word, odd, cost)

# Each row uses its own q, while c retains the original t relation.
rows = [
    (2, 27, (3308743, 33554432), (14133248, 143327232),
     'OOO', 3, 19, 'EOEEEE', 1, 2, 'OEOEEOEEO', 4, 415),
    (218, 243, (120775199, 134217728), (1160751104, 1289945088),
     'OOOOO', 5, 211, 'EOEEEE', 1, 2, 'OEOOEEEOEOO', 6, 4495),
    (218, 729, (80516799, 268435456), (290187776, 967458816),
     'OOOOOO', 6, 665, 'EOEEEEEE', 1, 2, 'OEOOEOEOEOEEEO', 7, 14093),
    (1676, 2187, (237076881381, 309237645312),
     (8900421632, 11609505792), 'OEOEEEOEEEEOO', 5, 11005,
     'EOEEEE', 1, 2, 'OOEOOEEEEEEEEEEOEEO', 6, 361213),
]
for t0, dt, v, target, wx, ox, bx, wyx, oyx, byx, wyv, oyv, byv in rows:
    x = (c[0] + c[1] * t0, c[1] * dt)
    path(X(v), X(x), wx, ox, bx)
    path(Y(x), target, wyx, oyx, byx)
    path(Y(v), target, wyv, oyv, byv)

t = 1775333
z = c[0] + c[1] * t + 1
assert t % 1024 == 741 and t % 2187 == 1676
assert z % 6561 == 0 and z % 19683 != 0
assert vj[0] % 32 == 2
assert rows[-1][2][0] % 128 == 101
assert (rows[-1][2][0] + 1) % 32 == 6  # correction to the supplied note
print('PASS: 31 fixed affine books, parities, costs, and mixed k=8 branch')
