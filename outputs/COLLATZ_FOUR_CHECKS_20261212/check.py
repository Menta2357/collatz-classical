"""Exact affine replay for the paper checks. Coefficients represent b + a*j."""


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


# The same selector at s = 4m. Only the X endpoints agree at these clocks.
a, v = (308, 1296), (411, 1728)
replay(image(3, 2, a), "EO", (2, 1, 2), (695, 2916))
replay(image(3, 2, v), "OOEE", (4, 2, 5), (695, 2916))
replay(image(27, 20, a), "EEEE", (4, 0, 0), (521, 2187))
replay(image(27, 20, v), "OEEOEO", (6, 3, 65), (4691, 19683))

# D2-615, with the original shortcut convention.
w, i, v = (218651, 839808), (13665, 52488), (6219396, 23887872)
replay(w, 'OOEO', (4, 3, 23), image(27, 20, i))
replay(image(27, 20, v), 'E'*12, (12, 0, 0), image(3, 2, i))
require((3*i[1]) % 27 == 0 and (3*i[0]+2) % 27 == 11, 'D2 residue')
require(pow(2, 12, 27)*11 % 27 == 20 and all(
    pow(2, h, 27)*11 % 27 != 20 for h in range(12)), 'minimal lift')
require(image(3, 2, v)[1] == 2**15 * 3**7, 'slope')
replay(image(3, 2, v), 'EOOOEOEOEOEOOEO', (15, 9, 106774), (11207558, 43046721))
for c in range(2):
    top, rem = divmod(2**3287*w[c] - (61 if c == 0 else 0), 81)
    require(rem == 0 and 0 < i[c] < v[c] < 32*w[c] < top, 'original index')

# Accelerated odd-to-odd orbit, recording the actual valuations and additive.
def odd_path(start, valuations):
    x, total, cost = start, 0, 0
    smallest = None
    for length, expected in enumerate(valuations, 1):
        z = 3*x + 1
        require(x % 2 == 1 and (z & -z) == 2**expected, 'valuation')
        x = z >> expected
        cost = 3*cost + 2**total
        total += expected
        require(2**total*x == 3**length*start + cost, 'accelerated book')
        smallest = min(smallest or x, x)
    return x, (len(valuations), total, cost), smallest


n = 8187412831654847
prefix = (1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 4)
a, b = (1, 2, 2, 1), (1, 2)
w0, book, _ = odd_path(n, prefix)
require(book == (14, 21, 5940665), 'history')
w1, first, _ = odd_path(w0, a+b)
w2, second, _ = odd_path(w1, a+b)
require(first == second == (6, 9, 1229), 'AB')
require((w0, w1, w2) == (18673010713580779, 26587157832422635, 37855543085617387), 'cuts')
require(odd_path(n, prefix+2*(a+b))[1] == (26, 39, 6355666109993), 'W2 book')
require(odd_path(n, prefix+2*(a+b)+2*a) ==
        (60637260299007737, (34, 51, 49750699242053833), 12281119247482271), 'last cut')
q = [17*x + 101 for x in (w0, w1, w2)]
require([(z & -z).bit_length()-1 for z in q] == [10, 10, 13], 'reserves')
p0, p1, p2 = [z // 64**k for z, k in zip(q, (1, 1, 2))]
require(512*p1 == 729*p0 - 16 and 32768*p2 == 729*p1 - 16, 'recurrence')
require(2**24*p2 == 531441*p0 - 19856 and p1 > p0 > 16*p2, 'two transitions')

# One coefficient clock just outside the formal table.
d, k, h = 2301, 3647, 100000
power = 3**d
require(power.bit_length() == k, 'clock')
require(266*power < 3*h*(2**k-power) < 268*power, 'singletons')

# Two first low entries. Audit the shortcut prefix and first arrival at one.
def flight(x):
    states = [x]
    odds = cost = 0
    while x != 1 and len(states) <= 200:
        if x % 2:
            cost = 3*cost + 2**(len(states)-1)
            odds += 1
            x = 3*x + 1
        x //= 2
        require(2**len(states)*x == 3**odds*states[0]+cost, 'prefix')
        states.append(x)
    require(x == 1, 'timeout')
    return states


for n, v, odds, cost, end in [(1579993, 83320, 3, 29, 164), (3159949, 55546, 2, 11, 165)]:
    path = flight(n)
    require(min(path[:9]) > 83320 and path[9] == v, 'first entry')
    require(2**9*v == 3**odds*n + cost, 'entry book')
    require(len(path)-10 == end > 8*(v-1).bit_length(), 'suffix timeout')
require(17**32 <= 8*16**32 and 1*512 + 51*6 < 9*96, 'exponent slack')
print("Exact checks passed: selector boundary, D2, AB, d=2301, low entries.")
