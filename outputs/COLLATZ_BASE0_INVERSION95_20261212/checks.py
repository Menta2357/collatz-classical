"""Finite affine checks. Slopes, intercepts and physical parities are exact."""
from fractions import Fraction
from math import gcd


def require(ok, label):
    if not ok:
        raise ValueError(label)


def verify(endpoint, table):
    rows = [line.split() for line in table.read_text().splitlines()]
    require(len(rows) == 27 and min(int(row[0]) for row in rows) >= 5, "table")
    r0, dr = 3924, 2097152
    b0, db = 4191, 2239488
    require(r0 == 20+32*122 and dr == 32*65536, "row 20")
    require((54+81*122,81*65536) == (16*621,16*331776), "exact order four")
    require((81*621,81*331776) == (12*b0+9,12*db), "inverted index")
    require(b0 % 1024 == 95 and db % 1024 == 0, "phase 95")
    for x,dx,expected in [(r0,dr,[20]),(b0,db,[])]:
        hits = []
        for k,base,*_ in rows:
            require(dx % (2**int(k)) == 0, "phase slope")
            if x % (2**int(k)) == int(base):
                hits.append(int(base))
        require(hits == expected, "membership")
    require((r0+1) % 3 == 1 and dr % 3 == 2, "original admission")
    for r,step,wrong,wx,wy,m,dm,bx,by in [
        (10,16,0,"EEEO","OOEE",26909237,43046721,(15,48671446),(13,45482800)),
        (65,128,1,"OEEEEEO","EOEOOEE",65580878,129140163,(16,236191874),(14,226625936)),
    ]:
        a,da = r0+dr*r,dr*step
        b,dd = b0+db*r,db*step
        x,dx = 8953+4782969*r,4782969*step
        require((-(a+1)*pow(da,-1,3)) % 3 == wrong, "admitted lifts")
        for i,slope,pre,middle,tail,cut,end,book in [
            (3*a+2,3*da,"EOOOOOOOOEO",(27*b+20,27*dd,9,38854),
             "OEOOEEOOEE",(3*x-1,3*dx,14,10631410),wx,bx),
            (27*a+20,27*da,"EEEEOOOOOEE",(3*b+2,3*dd,5,3376),
             "OOOOOEOEEE",(x,dx,11,3888560),wy,by),
        ]:
            require(endpoint(i,slope,pre) == middle, "inversion")
            require(endpoint(i,slope,pre+tail) == cut, "clock 21")
            require(endpoint(i,slope,pre+tail+end) == (m,dm,*book), "join")
        print(f"a={a}+{da}t, meeting={m}+{dm}t, clock={21+len(wx)}, omit t={wrong} mod 3 for freshness")
    require((65-10) % gcd(128,16) != 0 and gcd(3,128) == 1, "disjoint lifts")
    print("Share among eligible parameters of this exit only:", Fraction(1,16)+Fraction(1,128))

    # Limitation of one fixed pair of words, separate from the formal exclusions.
    residues = {int(row[1]) % 32 for row in rows}
    require(residues.isdisjoint({6,1,25,17,9}), "outside direct table")
    require(endpoint(20,288,"EE") == (5,72,0,0), "smaller index")
    require(endpoint(182,2592,"EO") == (137,1944,1,2), "second arm")
    z = [endpoint(47,648,"OOO"[:k]) for k in range(4)]
    q = [endpoint(137,1944,"OEO"[:k]) for k in range(4)]
    require([(i,j,u-v) for i,(u,p,*_) in enumerate(z)
             for j,(v,s,*_) in enumerate(q) if p == s] == [(2,2,4),(3,3,6)], "gaps")
    require(z[-1][1] % 2 == q[-1][1] % 2 == 1, "parity depends on parameter")
    print("6+96j: these fixed words fail. No exclusion.")
