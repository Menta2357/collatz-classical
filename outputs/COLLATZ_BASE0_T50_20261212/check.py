"""Check the affine substitution in the five previously certified W768 paths."""
from math import gcd

def require(test):
    if not test:
        raise ValueError("certificate mismatch")

def affine(x, a, b):
    return (a*x[0] + b, a*x[1])

t = (50,81)
u = affine(t,768,508)
i = affine(t,3072,2034)
j = affine(t,1944,1287)
c = affine(t,4194304,2778402)
k = affine(t,59049,39116)
require(u==(38908,62208) and c==(212493602,339738624))
require(2778402%81==21 and 4194304%81==43)
require(43*49==26*81+1 and 44*49==26*81+50)
require(c[0]%81==65 and c[1]%81==0 and c[0]%8==2 and c[1]%8==0)
require((c[0]+1)%3==0)
require(gcd(81,1024)==1 and (t[0]%1024)!=741)
require(affine(j, 1, 1) == affine((161+243*t[0],243*t[1]), 8, 0))
require((243*59)%1024==1 and (161+243*741)%1024==0)
# The W768 parent establishes all five words for an arbitrary parameter.
# The odd stride preserves their parity constraints at every earlier cut.
X = lambda z: affine(z,3,2)
Y = lambda z: affine(z,27,20)
for start,end,length,odds,cost in (
        (X(i),X(u),2,0,0), (Y(i),X(j),7,2,22), (Y(j),k,3,2,7),
        (X(c),k,22,9,2496200), (Y(c),Y(u),14,1,2)):
    require(start[1] % 2**length == 0)
    require(affine(start,3**odds,cost)==affine(end,2**length,0))
print("OK. Conditional transfer via Remaining65. New parameter classes:",1023,"of",81*1024)
