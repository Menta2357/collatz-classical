import json
from pathlib import Path
from fractions import Fraction
d = json.loads(Path(__file__).with_name("libros.json").read_text())
for e in d["edges"]:
    x,s,y,dest,c=map(int,(e["x"],e["s"],e["n"],e["d"],e["B"]))
    length, odds=e["m"],e["o"]
    assert s % (1<<length)==0
    assert (1<<length)*y==3**odds*x+c
    assert (1<<length)*dest==3**odds*s
    # Backward replay from the claimed endpoint, independent of forward discovery.
    curr=y
    for bit in reversed(e["w"]):
        if bit=="O":
            prev=Fraction(2*curr-1,3)
            assert prev.denominator==1 and prev.numerator%2==1
            curr=prev.numerator
        else:
            curr=2*curr
    assert curr==x
    assert len(e["w"])==length and e["w"].count("O")==odds
    print(e["name"],"PASS",length,odds,c)
def v2(n): return (n & -n).bit_length()-1
def check_eligible(v):
    assert v>0 and v2(v+2)<14 and (v+1)%3 and (v+1)%8192 and v%73728!=63484
    if v%4 in (0,1):
        a,b,off=(9,1,1) if v%4==0 else (81,25,5)
        h=a*(v//4)+b
        s=v2(h)
        assert s<off or (s-off)%2 or (3**((s-off)//2)*(h>>s))%8!=1
N,S=map(int,d["data"]["orig"])
for name in ("auxA","auxB","auxI","auxQ"):
    x,s=map(int,d["data"][name])
    # 2-adic tests, exact ternary residue, and outside support all remain fixed.
    assert 0<x<N and 0<s<S and s % (9*8192)==0
    for j in (0,1,17): check_eligible(x+s*j)
    print(name,"PASS",x)
assert list(map(int,d["data"]["term"]))==[616907,3**113]
print("PASS", "arithmetic checks only; see separate Lean integration")
def aff(name,k=1,b=0):
    x,s=map(int,d["data"][name])
    return k*x+b,k*s
X=lambda name:aff(name,3,2)
Y=lambda name:aff(name,27,20)
edges=[
 ("origX",X("orig"),X("piv")), ("aX",X("auxA"),X("piv")),
 ("aY",Y("auxA"),X("auxB")), ("bY",Y("auxB"),X("auxI")),
 ("iY",Y("auxI"),aff("term")), ("pivY",Y("piv"),aff("term")),
 ("qX",X("auxQ"),Y("piv")), ("origY",Y("orig"),Y("auxQ")),
]
for (name,src,dst),edge in zip(edges,d["edges"],strict=True):
    assert name==edge["name"]
    assert src==tuple(map(int,(edge["x"],edge["s"])))
    assert dst==tuple(map(int,(edge["n"],edge["d"])))
assert aff("orig") == (63484+73728*1178193516,73728*2**190)
assert 2**27*125957945==3**15*1178193516+6561*1884+1024
assert 2**27*(28697814*2**162)==3**15*2**190
print("PASS: all edges stitched to the same original; historical alpha=15")
