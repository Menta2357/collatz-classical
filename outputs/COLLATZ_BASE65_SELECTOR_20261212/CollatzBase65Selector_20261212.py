#!/usr/bin/env python3
"""Selector exterior completo de Base65, prueba exacta en papel, 2026-12-12.

E(n)=n/2 para n par; O(n)=(3n+1)/2 para n impar.
X(i)=3i+2; Y(i)=27i+20. P(i): C(X(i)) implica C(Y(i)).
Premisa: CollatzResidualBase0W768Complete.Remaining0 (la vigente).
Cada fila comprueba, para todo j natural, las tres confluencias
X(a)~X(u), Y(u)~X(v), Y(v)~Y(a), en ese orden. Aplicar P(u) y P(v).
La admisión usa outside, LowRank y Eligible0, no P de Base65.
Se verifica todo a%81=65 con a%4!=0 (32 filas impares y 20 filas a%4=2).
Para a%4=0 y a%81=65, a=308+324s: consumir el teorema Lean existente
CollatzResidualBase65RankOne.transferFamily, no recompilarlo.
Resultado combinado propuesto: Remaining0 implica todo LowResidual65;
componer con la equivalencia del proyecto para reducir Collatz a Remaining0.
Este archivo comprueba aritmética, no es certificado Lean.
"""

from math import gcd

# m,r,a,A,u,U,v,V, palabras de las seis órbitas; a= a+A*j, etc.
ROWS = [
    (64, 1, 65, 5184, 11224, 884736, 25255, 1990656, "O", "EOEEEOEEEE", "EE", "", "OEOEEEOEEEE", "OOOO"),
    (64, 2, 4034, 5184, 1008, 1296, 48418, 62208, "EE", "", "", "EEEO", "EOEEEEEE", "EOEEEO"),
    (64, 3, 2819, 5184, 25378, 46656, 240627, 442368, "OO", "EE", "", "OOEOOOEE", "OEEEEOEOEOEEEE", "OEEEOO"),
    (64, 5, 389, 5184, 12472, 165888, 399126, 5308416, "O", "EOEEEE", "", "EEOEO", "EOOEEOEEEEEEEE", "OOEO"),
    (64, 6, 4358, 5184, 17434, 20736, 15869572, 18874368, "", "EE", "EOEOOO", "EOOOEOEOEOEOOEEEEEE", "EEEEEEEEEEEEOEO", ""),
    (64, 7, 3143, 5184, 402402, 663552, 150900, 248832, "O", "EEEOEEEE", "EOEEEE", "EOO", "EEEEOEE", "OEO"),
    (64, 9, 713, 5184, 22840, 165888, 730902, 5308416, "O", "EOEEEE", "", "EEOEO", "EOOEEOEEEEEEOEE", "OOOEO"),
    (64, 11, 3467, 5184, 20806, 31104, 3551010, 5308416, "O", "EE", "", "EEEOEEOEO", "EOEEEEEEEOEEEE", "OEEO"),
    (64, 13, 1037, 5184, 24906, 124416, 354228, 1769472, "O", "EEEE", "", "EOOOOEE", "EEEEOEOEOEOEEEE", "OOEEO"),
    (64, 14, 5006, 5184, 1251, 1296, 120162, 124416, "EE", "", "OEE", "EEEOEEEO", "EOEEEE", "EOO"),
    (64, 15, 3791, 5184, 22750, 31104, 1092034, 1492992, "O", "EE", "", "EEEO", "EOEEEOEEEE", "OEOOO"),
    (64, 17, 1361, 5184, 232408, 884736, 522919, 1990656, "O", "EOEEEOEEEE", "EE", "", "OEOEEEOEEEE", "OOOO"),
    (64, 18, 146, 5184, 64, 2304, 8352, 294912, "EE", "EOEO", "EEOEEEEO", "EOEOEEEEOEOEEEE", "EEOEEOOOEEEEEE", "EOEEO"),
    (64, 19, 4115, 5184, 87802, 110592, 4994998, 6291456, "OOEO", "EEEEOOOOEE", "", "EEOEOOOEE", "EOOEEEEOEEEOEEEE", "O"),
    (64, 21, 1685, 5184, 53944, 165888, 1726230, 5308416, "O", "EOEEEE", "", "EEOEO", "EOOEEOEEEEEEEE", "OOEO"),
    (64, 22, 470, 5184, 6690, 73728, 11298, 124416, "", "EEEOEEO", "EOEEEEEEOEEEO", "EEEOEEOEE", "EOEEEE", "EOO"),
    (64, 23, 4439, 5184, 26638, 31104, 239748, 279936, "O", "EE", "", "", "EEEEEE", "OEOEO"),
    (64, 25, 2009, 5184, 48234, 124416, 434112, 1119744, "O", "EEEE", "", "", "EEOEEEEEE", "OOOEEO"),
    (64, 27, 4763, 5184, 28582, 31104, 4878114, 5308416, "O", "EE", "", "EEEOEEOEO", "EOEEEEEEEOEEEE", "OEEO"),
    (64, 29, 2333, 5184, 298722, 663552, 597442, 1327104, "O", "EEEOEEEE", "EOEEEE", "EEEOEOO", "EOEEEOEEEE", "OO"),
    (64, 30, 1118, 5184, 372, 1728, 26850, 124416, "EE", "EO", "EEEEO", "EEEOEEEE", "EOEEEE", "EOO"),
    (64, 31, 5087, 5184, 122106, 124416, 651235, 663552, "O", "EEEE", "", "OOEO", "OEEEOEOEEEE", "OEOO"),
    (64, 33, 2657, 5184, 453592, 884736, 1020583, 1990656, "O", "EOEEEOEEEE", "EE", "", "OEOEEEOEEEE", "OOOO"),
    (64, 34, 1442, 5184, 1708, 6144, 3844, 13824, "EE", "EOOEEEO", "EE", "", "EEEEEEEOO", "EOEEEE"),
    (64, 35, 227, 5184, 303, 6912, 29160, 663552, "OOEO", "OOOOEE", "OEO", "EOEEOOEE", "EEOOEEEEEEEE", "OEEEO"),
    (64, 37, 2981, 5184, 95416, 165888, 3053334, 5308416, "O", "EOEEEE", "", "EEOEO", "EOOEEOEEEEEEEE", "OOEO"),
    (64, 38, 1766, 5184, 7066, 20736, 6432388, 18874368, "", "EE", "EOEOOO", "EOOOEOEOEOEOOEEEEEE", "EEEEEEEEEEEEOEO", ""),
    (64, 39, 551, 5184, 70626, 663552, 26484, 248832, "O", "EEEOEEEE", "EOEEEE", "EOO", "EEEEOEE", "OEO"),
    (64, 41, 3305, 5184, 79338, 124416, 1692558, 2654208, "O", "EEEE", "", "EEOOEO", "EOOOEOEEOEEEEEE", "OOOEOO"),
    (64, 42, 2090, 5184, 522, 1296, 118944, 294912, "EE", "", "", "EOEOEEEEOEO", "EEOEEOOOEEEEOEE", "EOEOEO"),
    (64, 43, 875, 5184, 5254, 31104, 896802, 5308416, "O", "EE", "", "EEEOEEOEO", "EOEEEEEEEOEEEE", "OEEO"),
    (64, 45, 3629, 5184, 87114, 124416, 1238964, 1769472, "O", "EEEE", "", "EOOOOEE", "EEEEOEOEOEOEEEE", "OOEEO"),
    (64, 46, 2414, 5184, 603, 1296, 57954, 124416, "EE", "", "OEE", "EEEOEEEO", "EOEEEE", "EOO"),
    (64, 47, 1199, 5184, 7198, 31104, 345538, 1492992, "O", "EE", "", "EEEO", "EOEEEOEEEE", "OEOOO"),
    (64, 49, 3953, 5184, 674776, 884736, 1518247, 1990656, "O", "EOEEEOEEEE", "EE", "", "OEOEEEOEEEE", "OOOO"),
    (64, 50, 2738, 5184, 29218, 55296, 155808, 294912, "EEEO", "EEEOEEOEE", "EOEEEEEEOEE", "EOEOEEEEOEOEEEO", "EEOEEOOOEEEEEE", "EOEEO"),
    (64, 51, 1523, 5184, 13714, 46656, 173380, 589824, "OO", "EE", "", "EOOOEOOOEE", "EEEEEEOEOOEOEEEE", "OEEEEO"),
    (64, 53, 4277, 5184, 25666, 31104, 205333, 248832, "O", "EE", "", "OEO", "OOEOEEEEEE", "OOEOEO"),
    (64, 54, 3062, 5184, 12250, 20736, 11150980, 18874368, "", "EE", "EOEOOO", "EOOOEOEOEOEOOEEEEEE", "EEEEEEEEEEEEOEO", ""),
    (64, 55, 1847, 5184, 11086, 31104, 99780, 279936, "O", "EE", "", "", "EEEEEE", "OEOEO"),
    (64, 57, 4601, 5184, 589026, 663552, 1178050, 1327104, "O", "EEEOEEEE", "EOEEEE", "EEEOEOO", "EOEEEOEEEE", "OO"),
    (64, 59, 2171, 5184, 30885, 73728, 277971, 663552, "", "OEOEEEE", "", "", "OEEEEEEEEEEEO", "OEEOEE"),
    (64, 61, 4925, 5184, 6567, 6912, 315250, 331776, "OEO", "OOOEE", "", "EEEO", "EOEEOEEEEOEE", "OOEEEO"),
    (64, 62, 3710, 5184, 1236, 1728, 89058, 124416, "EE", "EO", "EEEEO", "EEEOEEEE", "EOEEEE", "EOO"),
    (64, 63, 2495, 5184, 59898, 124416, 319459, 663552, "O", "EEEE", "", "OOEO", "OEEEOEOEEEE", "OEOO"),
    (128, 10, 9866, 10368, 2466, 2592, 140328, 147456, "EE", "", "", "EOEEOOOEE", "EEOOEEOOEOEEEE", "EOEOEEO"),
    (128, 26, 794, 10368, 352, 4608, 4768, 62208, "EE", "EOEO", "EEOEEOEEO", "EOEOEEEE", "EEOEE", "EOEO"),
    (128, 58, 3386, 10368, 846, 2592, 48166, 147456, "EE", "", "", "EEOEEOOEO", "EOOEOEEOEEEEEO", "EOEOOEE"),
    (128, 90, 5978, 10368, 1494, 2592, 35872, 62208, "EE", "", "EOOEE", "EOEOEEEO", "EEOEE", "EOEO"),
    (128, 122, 8570, 10368, 2856, 3456, 20803362, 25165824, "EE", "EO", "EEOOEEO", "EEEOEEOEOEOOEOEEOEEEEEE", "EOEEEEEEEOEEEEEO", ""),
    (256, 74, 4682, 20736, 5548, 24576, 12484, 55296, "EE", "EOOEEEO", "EE", "", "EEEEEEOOEEO", "EOEOEEEE"),
    (256, 202, 15050, 20736, 3762, 5184, 20067, 27648, "EE", "", "", "OOEO", "OEEEOEOOEE", "EOEOEEEO"),
]

def check(ok, *msg):
    if not ok:
        raise ValueError(msg)

def vt(n):
    check(n > 0, "valoracion", n)
    return (n & -n).bit_length() - 1

def avoid(a, A, residue, mod):
    return (a - residue) % gcd(A, mod) != 0

def source(a, A):
    check(a > 0 and A > 0, "positividad")
    for residue, mod in ((2, 3), (8191, 8192), (16382, 16384), (28, 32)):
        check(avoid(a, A, residue, mod), "guard", a, A, residue, mod)
    check(A % 4 == 0, "fase")
    r = a % 4
    if r in (2, 3):
        return
    q, step = a // 4, A // 4
    c, C, minimum = (9*q+1, 9*step, 1) if r == 0 else (81*q+25, 81*step, 5)
    d = vt(c)
    check(vt(C) > d, "valuation not constant")
    if d < minimum or (d-minimum) % 2:
        return
    mult = 3 ** ((d-minimum)//2)
    check(avoid(mult*(c>>d), mult*(C>>d), 1, 8), "neighbor")

def run(a, A, w):
    start, slope = a, A
    B = o = 0
    for k, p in enumerate(w):
        check(A % 2 == 0 and a % 2 == (p=="O"), "parity", a, A, w, k)
        if p=="O":
            a, A = (3*a+1)//2, (3*A)//2
            B, o = 3*B+2**k, o+1
        else:
            check(p=="E", "letter")
            a, A = a//2, A//2
    check((a<<len(w)) == 3**o*start+B and (A<<len(w)) == 3**o*slope, "book")
    return (a,A), (len(w),o,B)

def pairs(row):
    m,r,a,A,u,U,v,V,xa,xu,yu,xv,yv,ya = row
    check(A==81*m and 0<a<A and a%81==65 and a%m==r, "CRT")
    source(u,U)
    source(v,V)
    inputs = (((3*a+2,3*A,xa),(3*u+2,3*U,xu)),
              ((27*u+20,27*U,yu),(3*v+2,3*V,xv)),
              ((27*v+20,27*V,yv),(27*a+20,27*A,ya)))
    for l,r in inputs:
        x,bx=run(*l)
        y,by=run(*r)
        check(x==y, "intersection", m, a, l, r)
        yield x,bx,by

def main():
    for r in range(256):
        count=sum(r % row[0] == row[1] for row in ROWS)
        check(count==int(r%4!=0), "partition",r,count)
    for row in ROWS:
        results=list(pairs(row))
        print(f"mod {row[0]:3} | fase {row[1]:3} | {results}")
    print(f"PASS: {len(ROWS)} filas disjuntas; {3*len(ROWS)} encuentros y {2*len(ROWS)} auxiliares. La fase a%4=0 usa RankOne.")

if __name__=="__main__":
    main()

