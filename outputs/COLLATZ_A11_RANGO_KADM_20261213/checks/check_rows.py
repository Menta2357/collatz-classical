"""Exact bounded audit of the sixteen listed physical row templates.

Each row uses a preselected admitted seed; bounded exponent rows also check
every permitted exponent. The Lean sheet proves the rank inequalities for all
parameters, so this script is a parity/book cross-check, not a coverage claim.
"""


def pair(tag, p):
    return {'K': (p, 9*p-1), 'A': (p, 3*p-4),
            'D': (p+1, p), 'M': (p, 9*p+2)}[tag]


def rank(tag, p):
    return {'K': 3*p, 'A': p, 'D': 2*p, 'M': 2*p}[tag]


def run(x, word):
    start, odd, add = x, 0, 0
    for j, letter in enumerate(word):
        assert letter == ('O' if x % 2 else 'E'), (start, word, j, x)
        if letter == 'O':
            odd += 1
            add = 3*add + 2**j
            x = (3*x+1)//2
        else:
            x //= 2
    assert 2**len(word)*x == 3**odd*start+add
    return x, (len(word), odd, add)


rows = []


def check(label, source, dest, first, second, reverse=False):
    x, y = pair(*source)
    u, bu = run(x, first)
    v, bv = run(y, second)
    target = pair(*dest)
    if reverse:
        target = target[::-1]
    assert (u, v) == target, (label, (u, v), target)
    assert rank(*dest) < rank(*source), (label, source, dest)
    rows.append(label)
    print(label, source, dest, bu, bv, 'reverse' if reverse else 'direct')


# 1: even binary reserve of K, including the exceptional first book.
for j in [1, 2]:
    v = 1
    k = 1+4**j*v
    kp = (1+3**j*v)//2
    words = ('OEE', 'EEO') if j == 1 else ('OE'*j+'E', 'EEE'+'OE'*(j-2)+'OO')
    check('K-even' if j == 1 else 'K-even-long', ('K', k), ('K', kp), *words)

check('K-to-A', ('K', 3), ('A', 8), 'OO', 'EO')
for j in [1, 2]:
    v = 1
    k = 1+2*4**j*v
    b = 1+3**(j+1)*v
    check('K-odd' if j == 1 else 'K-odd-long', ('K', k), ('D', b),
          'OE'*j+'O', 'EEE'+'OE'*(j-1))

check('A-to-A', ('A', 6), ('A', 5), 'EO', 'EO')
check('A-to-K', ('A', 8), ('K', 1), 'EEE', 'EEO')
check('A-to-D', ('A', 4), ('D', 1), 'EEO', 'EEE')
check('D-to-D', ('D', 5), ('D', 4), 'EO', 'OE')
check('D-to-K', ('D', 3), ('K', 1), 'EE', 'OO')

for h in range(2, 7):
    u = 3 if h % 2 == 0 else 1
    b = 2**h*u-2
    mp = (3**(h-1)*u-1)//4
    check(f'D-to-M-h{h}', ('D', b), ('M', mp), 'O'*h+'EO',
          'E'+'O'*(h-1)+'EE', True)

check('M-to-K-2mod8', ('M', 2), ('K', 1), 'EOE', 'EEO')
check('M-to-K-v1', ('M', 6), ('K', 2), 'EOOEE', 'EEEOO')
check('M-to-D-v3', ('M', 22), ('D', 19), 'EOOEO', 'EEEOE')

for e in range(3, 8):
    v = 1 if e % 2 else 3
    m = 2**(e+1)*v-2
    mp = (3**(e-1)*v-1)//4
    check(f'M-to-M-e{e}', ('M', m), ('M', mp),
          'EOO'+'O'*(e-2)+'EO', 'EEEE'+'O'*(e-3)+'EE', True)

m = 11
k = (3*m+1)//2
kp = (1+3**2)//2
check('M-odd-to-K', ('M', m), ('K', kp),
      'O'+'OE'*2+'E', 'O'+'EEE'+'OO')
check('M-23-to-K', ('M', 23), ('K', 10), 'OOOEEE', 'OEOEEO')
check('M-71-to-A', ('M', 71), ('A', 137), 'OOOEOEO', 'OEOEOEO')

assert len({x.split('-h')[0].split('-e')[0].replace('-long', '') for x in rows}) == 16
print('16 templates PASS; bounded exponents checked at every allowed value')

# Preselected falsifier for extending the M return past its e<=7 guard.
e, v = 8, 539
m = 2**(e+1)*v-2
mp = (3**(e-1)*v-1)//4
assert (m, mp) == (275966, 294698)
assert 3**e*v % 4 == 3 and 2*mp > 2*m
print('e=8 STOP outside graph:', m, mp, 2*m, 2*mp)
