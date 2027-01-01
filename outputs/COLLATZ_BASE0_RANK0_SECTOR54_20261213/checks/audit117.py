"""Reconstruct the initial point of each affine arm, working backwards."""
from pathlib import Path
import hashlib, json
from math import gcd
if not __debug__: raise RuntimeError("run without -O")
raw=Path(__file__).with_name("BOOKS117.json").read_bytes()
assert hashlib.sha256(raw).hexdigest()=="ff2f37833889b7fa894712a546c40052011440b945df50e783bbc283b4bf8dfa"
rows=json.loads(raw)
X=lambda i:[3*i[0]+2,3*i[1]]
Y=lambda i:[27*i[0]+20,27*i[1]]
phases=set()
N=0
for row in rows:
    a,inds=row['a'],row['sources']
    r,s=row['n0'],row['step']
    assert 0<=r<s and 32%s==0 and a==[117+162*r,162*s]
    for b in range(r,32,s):
        assert b not in phases
        phases.add(b)
    for i,g in inds:
        assert i%2==1 and g%2==0 and g%128==0 and i%128 not in {93,103,127}
        assert i%32 not in {13,15,17} and g%3==0 and i%3!=2
        assert (i-9)%gcd(g,54)
    assert len(inds)+1==len(row['links'])
    for h,(l,r) in enumerate(row['links']):
        assert l['start']==(Y(inds[h-1]) if h else X(a))
        assert r['start']==(X(inds[h]) if h<len(inds) else Y(a))
        assert l['end']==r['end']
        for arm in l,r:
            t,d=arm['end']
            s=arm['word']
            assert len(s)==arm['clock'] and s.count('O')==arm['odds']
            assert (t<<len(s))-3**s.count('O')*arm['start'][0]==arm['add']
            for bit in reversed(s):
                t*=2; d*=2
                if bit=='O':
                    t-=1
                    assert t%3==d%3==0
                    t//=3; d//=3
                assert t>0 and d>0 and d%2==0 and t%2==(bit=='O')
            assert [t,d]==arm['start']
            N+=1
assert len(phases)==32 and N==72
print('PASS',len(rows),'chains;',len(phases),'residues;',N,'reversed arms;',sum(len(r['sources']) for r in rows),'external transfers')
