"""Audit R0-6 from affine coefficients, independently of any Lean build."""
from pathlib import Path
import json
from hashlib import sha256

HERE=Path(__file__).resolve().parent

def require(test, label):
    if not test:
        raise ValueError(label)

def scale(pair, slope, const=0):
    return slope*pair[0]+const, slope*pair[1]

def X(i): return scale(i,3,2)
def Y(i): return scale(i,27,20)

def follow(start,w):
    m,s=start
    count=cost=0
    for i,step in enumerate(w):
        require(s%2==0 and step==('O' if m%2 else 'E'), (start,w,i,m,s))
        if m%2:
            m,s=3*m+1,3*s
            count,cost=count+1,3*cost+(1<<i)
        m,s=m//2,s//2
    require(scale((m,s),1<<len(w))==scale(start,3**count,cost),'affine identity')
    return (m,s),(len(w),count,cost)

a,u,L,t,v,r=(6,96),(1,24),(290,4096),(34,512),(40,576),(5,81)
D=scale(r,1,1)
s=scale(D,4,-1)
def books():
    expected=[
        (a,'X',X(u)),(L,'X',Y(u)),(L,'X',scale(s,3,2)),(L,'Y',s),(v,'X',s),
        (t,'X',X(a)),(t,'Y',X(r)),(v,'X',scale(X(r),3,2)),(v,'Y',Y(r)),(a,'Y',Y(r))]
    rows=json.loads((HERE/'books6.json').read_text())
    require(len(rows)==len(expected),'ten books')
    for row,(index,arm,end) in zip(rows,expected):
        a0,da,letter,w,k,o,B,x,dx=row
        require(((a0,da),letter,(x,dx))==(index,arm,end),'bridge endpoints')
        require(follow((X if arm=='X' else Y)(index),w)==(end,(k,o,B)),w)
    require(scale(s,1,1)==scale(D,4) and scale(X(r),1,1)==scale(D,3),'two factorizations')
    print('10/10 fixed words: parity, intercept, slope and additive term PASS')

def phase():
    # For D = 2^h c, c odd, both phases depend only on h mod 2 and c mod 4.
    for even_odd in (0,1):
        for c in (1,3):
            left=pow(3,even_odd+2,4)*c%4
            right=pow(3,even_odd+1,4)*c%4
            require(left==3*right%4 and {left,right}=={1,3},'opposite phases')
    for j3 in range(3):
        residue=lambda i:(i[0]+i[1]*j3+1)%3
        require(all(residue(i) for i in [a,u,v]),'permanent auxiliary')
        require(bool(residue(L))==(j3!=0) and bool(residue(t))==(j3!=2),'conditional')
        require(residue(r)==0,'P(r) unavailable')
    print('All four phase combinations and all three ternary residues PASS. P(r) excluded.')

def admission():
    table=HERE.parent/'COLLATZ_BASE0_DIRECT27_20261212'/'prefixes.txt'
    require(sha256(table.read_bytes()).hexdigest()=='a68f1280f5dd7c9c7fa2b0f7cf8675eec61a9cc4674677c9621f0897457a6f4e','parent table')
    phases=[line.split()[:2] for line in table.read_text().splitlines()]
    require(len(phases)==27 and all(int(k)>=5 and int(p)%32!=6 for k,p in phases),'no direct prefix')
    require(all(b%32==20 and d%32==0 for b,d in [(20975444,33554432),(136318804,268435456)]),'inversion')
    for (b,d),rank,reserve in [(a,3,0),(u,0,1),(L,2,0),(t,2,0),(v,1,0)]:
        for i,k in ((2,rank),(1,reserve)):
            require((b+i)%(2<<k)==1<<k and d%(2<<k)==0,'fixed valuation')
        require(b%8 not in (4,7) and d%8==0,'avoid prior supports')
        if (b,d)!=a:
            require(b%8!=6,'outside new support')
        require((b%4==2 and d%4==0) or (b%8 in (0,1) and d%8==0),'neighbor exclusion')
    # For a label equal to 6 modulo 32 the ternary test is the only filter left.
    require([i for i in (6,38,70) if (i+1)%3]==[6,70],'admitted classes mod 96')
    print('Before exclusion, labels 6 mod 32 admitted exactly at 6 and 70 mod 96.')

def variable(j):
    q=6+81*j
    h=(q&-q).bit_length()-1
    c=q>>h
    lhs=(3**(h+2)*c)%4
    if j%3:
        print('j',j,'P(u), P(L), P(v)')
        return
    if lhs==3:
        z,m=s[0]+j*s[1],h+2
    else:
        z,m=X(r)[0]+j*X(r)[1],h
    large=follow((3*z+2,0),'O'*m+'EE')
    small=follow((z,0),'O'*m+'EO')
    require(large[0]==small[0],'variable suffix')
    print('j',j,'h',h,'arm','L' if lhs==3 else 'R','meet',large[0][0],large[1],small[1])

if __name__=='__main__':
    books()
    phase()
    admission()
    for j in (0,1,6): variable(j)
