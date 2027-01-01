"""Exact affine replay of both physical paths in each phase and the common entry. The logical steps are in Lean."""
from pathlib import Path
from math import gcd

def require(test):
    if not test:
        raise ValueError("certificate mismatch")

def affine(x, a, b):
    return (a*x[0] + b, a*x[1])

def X(x):
    return affine(x, 3, 2)

def Y(x):
    return affine(x, 27, 20)

source = Path(__file__).with_name("CollatzResidualBase0T68.lean").read_text()

def replay(start, end, word, odds, cost):
    require('"'+word+'"' in source)
    x, o, b = start, 0, 0
    for n, letter in enumerate(word):
        require(x[1] % 2 == 0 and letter == "EO"[x[0] % 2])
        if letter == "O":
            x = affine(x, 3, 1)
            o, b = o+1, 3*b+2**n
        x = tuple(p//2 for p in x)
        require(affine(x, 2**(n+1), 0) == affine(start, 3**o, b))
    require((x, o, b) == (end, odds, cost))
    # Independently reconstruct every predecessor from the terminal.
    for letter in reversed(word):
        x = affine(x, 2, 0)
        if letter == "O":
            x = affine(x, 1, -1)
            require(all(p % 3 == 0 for p in x))
            x = tuple(p//3 for p in x)
        require(x[0] > 0 and x[1] % 2 == 0 and letter == "EO"[x[0] % 2])
    require(x == start)
    print("OK", word, (len(word), odds, cost), end)

a = (1730,2592)
b = (432,648)
require(affine(b,4,2) == a)
require(a[0]%32==2 and a[1]%32==0 and a[0]%81==29 and a[1]%81==0)
require(all(x%24==0 for x in b))
replay(X(a),X(b),"EE",0,0)
replay(affine(a,9,8),Y(b),"EO",1,2)
pairs = [
    (29,81,187,512,9,"OOEEOEEOO",5,919,"OEEOEEOEO",4,547),
    (677,2187,31192618,100663296,25,"EEEEEEEOEEEOEEEEOOEEOEEOO",7,60818560,"EOEOEOEEEEEEEEEEEEEEEOOEO",6,48236494),
    (1406,2187,64747050,100663296,25,"EEEEEEEOEEEOEEEEOOEEOEEOO",7,60818560,"EOEOEOEEEEEEEEEEEEEEEOOEO",6,48236494),
    (2135,6561,1023973,3145728,20,"OEOEEEOEEEEOOEEOEEOO",8,1902767,"OOEOOEEEEEEEEEEEOOEO",7,1509623),
    (6509,6561,3121125,3145728,20,"OEOEEEOEEEEOOEEOEEOO",8,1902767,"OOEOOEEEEEEEEEEEOOEO",7,1509623),
    (4322,19683,22637770282,103079215104,35,"EEEEEEEOEEEOEEEEEOEEEOEEEEOOEEOEEOO",9,62283524224,"EOEOEOEEEEEEEEEEOEEOEEEEEEEEEEEOOEO",8,49411606078),
    (10883,19683,56997508650,103079215104,35,"EEEEEEEOEEEOEEEEEOEEEOEEEEOOEEOEEOO",9,62283524224,"EOEOEOEEEEEEEEEEOEEOEEEEEEEEEEEOOEO",8,49411606078),
    (17444,59049,3717331,12582912,22,"OOEOOEOEEEOEEEEEOOEEOO",10,8352461,"OEEEEEEEOOEOOEOEEEOOEO",9,8240801),
    (56810,59049,12105939,12582912,22,"OOEOOEOEEEOEEEEEOOEEOO",10,8352461,"OEEEEEEEOOEOOEOEEEOOEO",9,8240801),
    (37127,59049,15823279,25165824,23,"OOOOEEEEEOEEEEOOEEOEEOO",10,15228697,"OEOOOEOOEEEEEEEEEEEOOEO",9,12092293),
    (191,729,807,3072,10,"OOOEEOEEOO",6,2081,"OEOEEEOOEO",5,1661),
    (434,729,1831,3072,10,"OOOEEOEEOO",6,2081,"OEOEEEOOEO",5,1661),
]
weight = 0
for x,d,v,f,n,wx,ox,bx,wy,oy,by in pairs:
    require(len(wx)==len(wy)==n and x%81==29 and d%81==0)
    require(f%32==0 and (v%8==2 or v%32==5 or (v%4==3 and v%32!=31)))
    if d==81:
        require(x==29 and all(((v+f*i+1)%3==0)==(i==2) for i in range(3)))
        weight += 2*(59049//243)
    else:
        require((v+1)%3!=0 and f%3==0 and 59049%d==0)
        weight += 59049//d
    replay(X((v,f)),affine((x,d),9,8),wx,ox,bx)
    replay(Y((v,f)),Y((x,d)),wy,oy,by)
require(weight==59049//81)
require(affine((68,81),4194304,2778402)==affine((111107,131072),2592,1730))
require(508+768*68==52732 and gcd(81,1024)==1)
print("OK. New classes per 81*1024 parameters:",1023)
