from pathlib import Path
from math import gcd
import json
def X(i):return (3*i[0]+2,3*i[1])
def Y(i):return (27*i[0]+20,27*i[1])
def arm(x,w):
    a,d=x; o=B=0
    for s,p in enumerate(w):
        assert d%2==0 and a%2==(p=='O'),(x,w,s,a,d)
        if p=='O':a,d,B,o=3*a+1,3*d,3*B+2**s,o+1
        a//=2;d//=2
    assert (2**len(w)*a,2**len(w)*d)==(3**o*x[0]+B,3**o*x[1])
    return ((a,d),(len(w),o,B))
def link(x,w,y,g):
    (l,L),(r,R)=arm(x,w),arm(y,g)
    assert l==r,(x,w,l,y,g,r)
    print(w,g,l,L,R)
def path(x,y,w):
    a,d=x
    def piece(x,s):
        f=s.rstrip('oe')
        return arm(x,f),s[len(f):][::-1].upper()
    for s in w.split("P")[:-1]:
        ((a,d),book),g=piece(x,s)
        for t in g[::-1]:
            if t=='E':a*=2;d*=2
            else:
                assert a%3==2 and d%3==0
                a=(2*a-1)//3; d=2*d//3
        assert a%3==2 and d%3==0
        h=(a-2)//3,d//3
        print("helper",h,h[0]%128,h[0]%9)
        assert h[0]%128 in (11,83,21,23,3) and h[1]%128==0 and h[0]%3!=2 and h[1]%3==0 and h[0]%gcd(9,h[1])!=0
        link(x,s.rstrip('oe'),X(h),g)
        x=Y(h)
    s=w.split('P')[-1]
    link(x,s.rstrip('oe'),y,piece(x,s)[1])
a,b,c,u=(63,162),(1813,4608),(4835,12288),(38685,98304)
for l,w,r,g in [(X(a),'O',X(b),'OEOEOEEEE'),(Y(b),'OOEOEEEE',X(c),'OOEOEOEOEEO'),(Y(c),'',X(u),'OEO'),(Y(u),'OOEEEEOEEEOEEEE',Y(a),'O')]:
    link(l,w,r,g)
x,y=(7748,19683),(23240,59049)
link(X(c),'OOEOEOEOEEOO',x,'')
link(Y(c),'OEEEOEOEOOEO',y,'')
path(x,y,'ooeeeeoeeeeooPOEEOOOEEoeooPOEEEEEEEE')
assert [n for n in range(9) if (u[0]+u[1]*n)%54==9]==[4]
z=(u[0]+4*u[1],9*u[1])
path(X(z),Y(z),'OeeeeoeoeoPOOEOEEEEoPoeoeeoeooPOEEEOOEEEEEEoo')

