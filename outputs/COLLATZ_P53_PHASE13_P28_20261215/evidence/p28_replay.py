"""Reconstruct the physical chain directly from k >= 1, independent of the Lean generator."""
from pathlib import Path
from math import gcd
import json
if not __debug__: raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent
def check_chain():
 def lin(p,b,c):
  x,y=p
  return (b*x+c,b*y)
 X=lambda p:lin(p,3,2)
 Y=lambda p:lin(p,27,20)
 d=2**110-1,2**110
 def E(n):return lin(d,3**n,-1)
 def J(n):
  a,b=lin(d,3**n,-9)
  assert a%12==b%12==0
  return a//12,b//12
 books={}
 def path(key,p,k):
  x,y=p;word='';o=B=0
  for t in range(k):
   assert y%2==0
   odd=x%2; word+='EO'[odd];o+=odd
   x,y=((1+2*odd)*x+odd)//2,(1+2*odd)*y//2
   B=(1+2*odd)*B+(odd<<t)
   assert (x<<(t+1),y<<(t+1))==lin(p,3**o,B)
  assert key not in books
  books[key]=dict(start=p,end=(x,y),word=word,k=k,odd=o,additive=B)
  return x,y
 def c(s,x):return s-x,s
 leaves={19:(c(3**34*2**78,3882959),37,7,63,33),
         21:(c(3**49*2**55,6641891),53,0,62,9),
         23:(c(3**43*2**67,37318497),41,0,97,56),
         27:(c(3**34*2**78,3882965),44,14,108,78)}
 margins={}
 a,da=J(19)
 for n in range(19,31,2):
  j=J(n)
  assert path(f'in{n}',E(n),2)==X(j)
  assert path(f'out{n}',E(n+1),2)==Y(j)==path(f'next{n}',E(n+2),2)==X(J(n+2))
  if n in [25,29]:
   h={25:16,29:102}[n]
   assert path(f'directX{n}',X(j),h)==path(f'directY{n}',Y(j),h)
   continue
  v,l,m,r,s=leaves[n]
  assert path(f'xj{n}',X(j),l)==path(f'xv{n}',X(v),m)
  assert path(f'yj{n}',Y(j),r)==path(f'yv{n}',Y(v),s)
  assert all((v[0]-res)%gcd(v[1],mod) for mod,res in [(32,3),(2048,341),(2048,1075),(2048,7),(256,199),(2048,13),(2048,283),(2048,941)])
  b,db=v
  margin=(729*3*(2*a+1)-4096*(2*b+1),729*3*2*da-4096*2*db)
  assert min(margin)>0
  margins[n]=dict(origin=J(19),source=v,margin=margin)
 assert len(books)==38 and len(margins)==4
 return dict(parameter='t = k-1',books=books,margins=margins)
if __name__=='__main__':
 p=here/'EVIDENCIA.json'
 out=check_chain()
 s=json.dumps(out,indent=2)+'\n'
 if not p.exists(): p.write_text(s)
 assert p.read_text()==s
 print('PASS, 38 path instances including identities, all four margins at j19')
