"""Audit disjointness and each affine prefix, including all physical parities."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations

def check(ok, *data):
    if not ok:
        raise ValueError(data)

def read():
    raw = Path(__file__).with_name('prefixes.txt').read_bytes()
    print('SHA256',sha256(raw).hexdigest())
    rows = []
    for line in raw.decode().splitlines():
        k,a,direction,xw,xc,yw,yc,s,ds=line.split()
        k,a,s,ds=map(int,(k,a,s,ds))
        check(0<=a<2**k and direction in ('N','R'),a)
        end = []
        for b,f,w,c in [(3*a+2,3,xw,xc),(27*a+20,27,yw,yc)]:
            start=b
            check(len(w)==k and set(w)<=set('OE'),a,w)
            odd,cost=map(int,c.split(','))
            for step in w:
                check((b%2==1)==(step=='O'),a,w,b)
                b=(3*b+1)//2 if b%2 else b//2
            check(odd==w.count('O') and 2**k*b==3**odd*start+cost,a,c)
            end.append((b,f*3**odd))
        if direction=='R':
            end.reverse()
        check(end==[(3*s+2,3*ds),(s,ds)],a,end)
        rows.append((a,k,s,ds))
    for (a,k,*_), (b,j,*_) in combinations(rows,2):
        check((a-b)%2**min(k,j)!=0,a,b)
    check(len(rows)==27)
    print('PASS 27 disjoint prefix classes, 54 affine paths. Prefix support mod 1024:',sum(1024>>k for a,k,s,ds in rows))
    return rows

if __name__=='__main__':
    read()
