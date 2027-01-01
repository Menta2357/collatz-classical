"""Two coefficients and every physical parity, then the exact exterior tests."""
from math import gcd
import json
from pathlib import Path
from hashlib import sha256
rows=[[0,2,"OeeeeoeoeoPPOEEEOOeeeeoeoeoPOOEOEEEEOEEoeooeooPOEEEEEEEEoeooeoeeoeooPOEEEOOEEEEEEoo"],[1,3,"OeeeeoeoeoPOOEOEEEEOEEoeo"],[3,6,"OOEEOeeeeoeoeeeooPOEEOOEOEEEEoeeoeoeoeoeoPOOEOEEOEEEEEEooeoooeeoeoeeoPOOOEEEEEOEEOOEEoeoeeo"],[19,6,"eeoPeeooeeooPOEEOEOEEEEOEEEEEOeeoeeo"],[7,5,"OOEOeeoooeeoeoeeoPOOOEEEEEOEEOEEoeeeo"],[11,5,"OOeeeeeeooeoeeeooPOEEPOEEEOEOPoeooPOEEEEEEEEoeoeeoooPOEOEEEOEEEEoooooeoeeoPOOOEEEOOeeeeoeoeoooeooPOEEEEOEEEEEOEEEEooeeo"],[15,5,"OeeeeoeoeoPOOEOEEEEoeeoeoeeeoooPOEOEEOEEoeoeeeoPOOOOEOeeoooooPOEOOEEEOEEOOEEoeoeeooPOEEOEEEEEEoooooeeoooooPPOOEEEEOOEEoeooeoeooeoeeoPOOOEEoeooPOEEEOEOEOEEEEoeeooooeooeooPOEEEEEEOEE"]]

def arm(aff, word):
    a,d=aff;odds=B=0
    for s,p in enumerate(word):
        assert d%2==0 and a%2==(p=='O') and p in 'EO'
        if p=='O':a,d,B,odds=3*a+1,3*d,3*B+2**s,odds+1
        a//=2;d//=2
    assert (2**len(word)*a,2**len(word)*d)==(3**odds*aff[0]+B,3**odds*aff[1])
    return {"start":aff,"word":word,"clock":len(word),"odds":odds,"add":B,"end":[a,d]}

def X(I):return [3*I[0]+2,3*I[1]]
def Y(I):return [27*I[0]+20,27*I[1]]
def nohit(a,d,r,m):return (a-r)%gcd(m,d)!=0
def guard(a,d):
    assert a>0 and d>0 and a%2==1 and d%2==0
    for r,m in [(2,3),(8191,8192),(15,32),(17,32),(13,32),(103,128),(93,128),(9,54)]:
        assert nohit(a,d,r,m),(a,d,r,m)
    # NeighborGuard on odd labels would need a=4b+1 with 32 | 81b+25 (i.e. a=93 mod128).
def verify(n,d,path):
    A=[117+162*n,81*2**d]
    chain=[A];links=[]
    parts=path.split('P')
    for s,leg in enumerate(parts):
        start=X(A) if s==0 else Y(chain[-1])
        direct=leg.rstrip('oe')
        inv=leg[len(direct):]
        assert all(p in 'oe' for p in inv)
        l=arm(start,direct)
        x,m=l["end"]
        for p in inv:
            if p=='e':x*=2;m*=2
            else:
                assert x%3==2 and m%3==0
                x=(2*x-1)//3;m=2*m//3
        if s==len(parts)-1:
            right=Y(A)
        else:
            assert x%3==2 and m%3==0
            i=[(x-2)//3,m//3]
            guard(*i);chain.append(i)
            right=X(i)
        assert [x,m]==right
        r=arm(right,inv[::-1].upper())
        assert l["end"]==r["end"]
        links.append([l,r])
    return {"n0":n,"step":2**(d-1),"a":A,"sources":chain[1:],"links":links}

assert all(sum(int((j-n)%2**(d-1)==0) for n,d,_ in rows)==1 for j in range(32))
cert=[verify(*row) for row in rows]
print([(r["n0"],r["step"],len(r["sources"])) for r in cert])
print("links",sum(len(r['links']) for r in cert),"sources",sum(len(r["sources"]) for r in cert))
if __name__=="__main__":
    data=json.dumps(cert,indent=2)+"\n"
    dest=Path(__file__).with_name("BOOKS117.json")
    if dest.exists():assert dest.read_text()==data
    else:dest.write_text(data)
    print(sha256(data.encode()).hexdigest())

