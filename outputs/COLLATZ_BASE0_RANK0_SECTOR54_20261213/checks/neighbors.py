"""Four preselected exact checks; no search or sweep."""


def run(x, word):
    odds = 0
    additive = 0
    start = x
    for j, letter in enumerate(word):
        assert letter == ('O' if x % 2 else 'E'), (start, word, j, x)
        if letter == 'O':
            odds += 1
            additive = 3 * additive + 2**j
            x = (3 * x + 1) // 2
        else:
            x //= 2
    assert 2 ** len(word) * x == 3**odds * start + additive
    return x, len(word), odds, additive


for m, v in [(1, 1), (1, 9), (2, 1)]:
    k = 1 + 2 * 4**m * v
    t = 3 ** (m + 1) * v
    low = run(k, 'OE' * m + 'O')
    high = run(9 * k - 1, 'EEE' + 'OE' * (m - 1))
    assert (low[0], high[0]) == (t + 2, t + 1)
    assert 2 * (t + 2) < 3 * k
    print('K', m, v, low, high)

m, v = 1, 9
k = 1 + 2 * 4**m * v
t = 3 ** (m + 1) * v
assert t % 16 == 1
upper = run(t + 2, 'OOEE')
lower = run(t + 1, 'EOEO')
assert upper[0] == lower[0] == 47
print('adjacent meet', upper, lower)

j = 11
x = 4 + 8 * j
left = run(x, 'EEO')
right = run(3 * x - 4, 'EEE')
assert (left[0], right[0]) == (35, 34)
assert run(left[0], 'OOEE')[0] == run(right[0], 'EOEO')[0]
print('A', left, right)
