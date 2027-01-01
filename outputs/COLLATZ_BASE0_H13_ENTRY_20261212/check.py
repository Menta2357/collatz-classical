"""One fixed auxiliary and its two finite, uniform-prefix contrasts."""

from math import gcd


def path(start, word):
    value, slope = start  # affine in z
    odds = cost = 0
    for clock, letter in enumerate(word):
        assert slope % 2 == 0
        assert letter == ("O" if value % 2 else "E")
        if letter == "O":
            value, slope = 3 * value + 1, 3 * slope
            odds += 1
            cost = 3 * cost + 2**clock
        value //= 2
        slope //= 2
    assert 2 ** len(word) * value == 3**odds * start[0] + cost
    assert 2 ** len(word) * slope == 3**odds * start[1]
    return value, slope, odds, cost


q = (602, 729)
w = (498759676, 603979776)
c = (236716023, 286654464)
i = (374069757, 452984832)
Xw = (3 * w[0] + 2, 3 * w[1])
Xi = (3 * i[0] + 2, 3 * i[1])
Yi = (27 * i[0] + 20, 27 * i[1])
Xc = (3 * c[0] + 2, 3 * c[1])
assert (2**24 * q[0] - 593) == 27 * i[0]
assert 2**24 * q[1] == 27 * i[1]
assert tuple(x - y for x, y in zip(w, i)) == (124689919, 150994944)
assert i[0] % 73728 == 47613 and i[1] % 73728 == 0
assert (i[0] + 1) % 3 == 1 and i[1] % 3 == 0
assert (i[0] + 1) % 8192 == 6654 and i[1] % 8192 == 0
assert i[0] % 4 == 1 and i[1] % 4 == 0
assert (81 * ((i[0] - 1) // 4) + 25) % 32 == 8
assert (81 * (i[1] // 4)) % 32 == 0
assert path(Xw, "EO") == (*Xi, 1, 2)
assert Yi == (2**24 * q[0] - 573, 2**24 * q[1])
assert Xc == (2**17 * 9 * q[0] - 25, 2**17 * 9 * q[1])

left = [path(Yi, "")]
right = [path(Xc, "")]
left_word = "OOEEEOOOOOEEEEEEOEEOEOOE"
right_word = "OOOEOOOEEEOOOOEOO"
assert len(left_word) == 24 and len(right_word) == 17
for n in range(1, 25):
    left.append(path(Yi, left_word[:n]))
for n in range(1, 18):
    right.append(path(Xc, right_word[:n]))
assert [j for j in range(18) if left[j + 7][2] - right[j][2] == 2] == [6, 10]
for j, expected in [(6, -61), (10, -11)]:
    l, r = left[j + 7], right[j]
    assert l[1] == r[1] and l[0] - r[0] == expected
assert left[13] == (2**11 * 3**7 * q[0] - 152, 2**11 * 3**7 * q[1], 7, 7967)
assert right[6] == (2**11 * 3**7 * q[0] - 91, 2**11 * 3**7 * q[1], 5, 251)
assert left[17] == (2**7 * 3**8 * q[0] - 28, 2**7 * 3**8 * q[1], 8, 89437)
assert right[10] == (2**7 * 3**8 * q[0] - 17, 2**7 * 3**8 * q[1], 6, 817)
print("PASS: one source, two physical books, both prefix obstructions")
