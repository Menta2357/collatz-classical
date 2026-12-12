"""Affine replay and exact accounting of two disjoint families of LABELS."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
from math import gcd

here = Path(__file__).resolve().parent

def require(test, name):
    if not test:
        raise ValueError(name)

def X(i): return (3*i[0]+2, 3*i[1])
def Y(i): return (27*i[0]+20, 27*i[1])

def follow(start,w):
    # Recover the word from the affine trajectory, refusing variable parities.
    x,s=start
    o=b=0
    for i,step in enumerate(w):
        require(not s%2 and step==('O' if x%2 else 'E'),(start,w,i))
        if x%2: x,s,o,b=3*x+1,3*s,o+1,3*b+2**i
        x,s=x//2,s//2
    require((x<<len(w),s<<len(w))==(3**o*start[0]+b,3**o*start[1]),w)
    return (x,s),(len(w),o,b)

A=(84,128)
U=(63,96)
V=(339,512)
B=(A[0]+170*A[1],256*A[1])
W=(192*B[0]+229,192*B[1])
Z=(24*B[0]+27,24*B[1])
def links():
    rows=json.loads((here/'books84.json').read_text())
    first=(165887,248832)
    second=(1119737,1679616)
    third=(124415,186624)
    expected=[(A,'X',X(U)),(V,'X',Y(U)),(V,'Y',(215,324)),(A,'Y',(215,324)),
              (B,'X',first),(W,'X',first),(W,'Y',second),(Z,'X',second),
              (Z,'Y',third),(B,'Y',third)]
    require(len(rows)==len(expected),'count')
    for row,(index,arm,dest) in zip(rows,expected):
        n,m,raw,w,k,o,b,y,s=row
        require((n,m)==index and arm==raw and (y,s)==dest,'endpoints')
        require(follow((X if arm=='X' else Y)(index),w)==(dest,(k,o,b)),w)
    print('Ten physical books PASS. Original and exceptional progression',A,B)
    require((U[0]+1,U[1])==(32*2,32*3) and (-2*pow(3,-1,256))%256==170,'exception')
    require((U[0]+1)%3==1 and not U[1]%3,'U')
    require((V[0]-A[0])%3==(V[1]-A[1])%3==0,'V')
    require((W[0]+1)%3==2 and (Z[0]+1)%3==1 and not W[1]%3 and not Z[1]%3,'W,Z')
    for (n,m),residue in zip((U,V,W,Z),(31,19,5,27)):
        require(n%32==residue and not m%32 and n%2==1,'rank and supports')
        if (n,m)!=U: require((n+1)%8!=0,'reserve')
        if n%4==1:
            require((81*((n-1)//4)+25)%4==2 and (m//4)%4==0,'odd neighbor guard')
    print('Auxiliaries avoid 6, 15, 20, 28 mod 32. Exceptional residue 170 mod 256 PASS.')

def account():
    table=here.parent/'COLLATZ_BASE0_DIRECT27_20261212'/'prefixes.txt'
    require(sha256(table.read_bytes()).hexdigest()=='a68f1280f5dd7c9c7fa2b0f7cf8675eec61a9cc4674677c9621f0897457a6f4e','table')
    hits=[]
    for row in table.read_text().splitlines():
        k,a0,rev,_,_,_,_,s,ds=row.split()
        if (int(a0)-84)%gcd(128,2**int(k))==0:
            hits.append((int(k),int(a0),rev,int(s),int(ds)))
    require(hits==[(5,20,'N',53,81)],hits)
    require((54+81*2,81*4)==(108*2,108*3),'s+1')
    require((3**2*27)%4==3 and (3**3*27)%4==1,'direct phase')
    require((A[0]+1)%3==1 and A[1]%3==2,'admission')
    require((3924-84)//128==30 and (3924-84)%128==0 and 2097152//128==16384,'R0-95 origin')
    require((2+3*30,3*16384)==(4*23,4*12288),'h=4 and odd unit 3 mod 4')
    require(10%gcd(16,128)!=65%gcd(16,128),'overlap')
    for r,step,a,da in [(10,16,20975444,33554432),(65,128,136318804,268435456)]:
        require((3924+2097152*r,2097152*step)==(a,da),'prior supports')
    gross=Fraction(1,128)*Fraction(2,3)*Fraction(1,2)
    old=Fraction(2,3)*(Fraction(1,2**25)+Fraction(1,2**28))
    require(old==Fraction(3,2**27),'deduction')
    print('Only for natural index labels. Not a density of convergence.')
    print('R0-84 after Direct, paid earlier, fresh',gross,old,gross-old)
    print('Combined fresh share including R0-6',gross-old+Fraction(1,96))

if __name__=='__main__':
    links()
    account()
