"""Affine check for three reported subfamilies. No search or Lean build."""
from hashlib import sha256
from pathlib import Path
from fractions import Fraction
from math import gcd
def require(cond,tag):
    if not cond: raise ValueError(tag)
def path(index, arm, n):
    a,d=index
    x,m=(3*a+2,3*d) if arm=='X' else (27*a+20,27*d)
    b,z=x,m
    w=''
    o=C=0
    for i in range(n):
        require(m%2==0,(a,i,'slope'))
        if x%2:
            x,m=3*x+1,3*m
            C=3*C+2**i
            o+=1
            w+='O'
        else:w+='E'
        x,m=x//2,m//2
    require((x*2**n,m*2**n)==(b*3**o+C,z*3**o),'affine history')
    return (x,m),w,(n,o,C)
def meet(i,arm,n,j,other,m):
    left=path(i,arm,n)
    right=path(j,other,m)
    print(i, arm, left, j, other, right)
    require(left[0]==right[0],'different cuts')
    return left[0]
A=(60838,98304)
B=(742,12288)
U=(418,6912)
V=(208,3456)
for a,d in [A,B]:
    require(a%96==70 and d%96==0,'original')
table=Path(__file__).resolve().parent.parent/'COLLATZ_BASE0_DIRECT27_20261212/prefixes.txt'
require(sha256(table.read_bytes()).hexdigest()=='a68f1280f5dd7c9c7fa2b0f7cf8675eec61a9cc4674677c9621f0897457a6f4e','Direct27')
rows=[line.split() for line in table.read_text().splitlines()]
require(len(rows)==27 and all(int(row[0])>=5 and int(row[1])%32!=6 for row in rows),'prefix')
for i in [U,V]:
    require(i[0]<B[0] and i[1]<=B[1] and i[0]%32!=6,'auxiliary domain')
require((A[0]-B[0])%gcd(A[1],B[1])!=0,'overlap')
for a,d in (A,B,U,V):
    k=((a+2)&-(a+2)).bit_length()-1
    require(k<14 and d%(2**(k+1))==0,'rank')
    require(a%2==0 and d%2==0 and (a+1)%3 and d%3==0,'eligibility')
    require((a%4==2 or a%8==0) and d%8==0,'neighbor')
    require(a%32 not in (28,15,20) and not d%32 and a%96!=6 and d%96==0,'excluded')
    print(a,'rank',k,'mod32',a%32)
require(meet(A,'X',15,A,'Y',15)==(4061,6561),'direct')
meet(B,'X',6,U,'X',2)
meet(U,'Y',6,V,'X',5)
meet(B,'Y',12,V,'Y',7)
T=(70,6144)
U3,V3,W3=(34,3072),(3,324),(39,3456)
TE=(70+6144*1871,6144*2048)
Z3=(179616,196608)
require(T[0]==70 and T[1]%96==0 and T[1]%32==0,'third target')
require((T[0]+1)%3 and T[1]%3==0 and (T[0]+2)%16==8,'third admission')
meet(T,'X',11,U3,'X',10)
meet(U3,'Y',10,V3,'X',2)
meet(V3,'Y',2,W3,'X',7)
meet(W3,'Y',7,T,'Y',11)
meet(TE,'X',22,Z3,'X',16)
meet(TE,'Y',22,Z3,'Y',16)
require(TE[0]==11495494 and TE[1]==12582912,'exception')
require((-pow(81,-1,2048))%2048==1871,'8192 guard on V3+1')
for a,d in (A,B):
    require((a-T[0])%gcd(d,T[1])!=0,'third overlap')
for (a,d),(bound,slope) in [(U3,T),(V3,T),(W3,T),(Z3,TE)]:
    require(a<bound and d<=slope,'smaller')
    require((a+1)%3 and d%3==0,'ternary')
    k=((a+2)&-(a+2)).bit_length()-1
    require(k<14 and d%(2**(k+1))==0,'rank')
    require((a%4 in (2,3) or a%8==0) and d%4==0,'neighbor')
    if (a,d)!=V3:
        require((a+1)%gcd(8192,d) and (a%32) not in [6,15,20,28] and not d%32,'outside')
    else:
        require((a+1,d)==(4,4*81) and a%4==3,'central guard')
        require((a+3*d)%32==15 and d%32==4,'phase 15 iff t=3 mod 8')
# When V3 is 15 mod 32 reuse only the two actual dependencies of Base0Outside15.
q=(V3[0]+3*V3[1],8*V3[1])
p=(6*q[0]+4,6*q[1])
z=(288*q[0]+226,288*q[1])
require(q[0]%32==15 and q[1]%32==0 and p[0]%32==30 and z[0]%32==2,'local 15')
for base,step in (p,z):
    require(base%4==2 and step%32==0 and (base+1)%3 and step%3==0,'phase 15 auxiliary')
    rank=((base+2)&-(base+2)).bit_length()-1
    require(rank<14 and step%(2**(rank+1))==0,'phase 15 rank')
meet(q,'X',1,p,'X',2)
meet(p,'Y',0,z,'X',4)
meet(z,'Y',10,q,'Y',5)
share=Fraction(96,A[1])+Fraction(96,B[1])+Fraction(96,T[1])
require(share==Fraction(25,1024),'disjoint share')
print('Share of j from these three rules only:',share)
