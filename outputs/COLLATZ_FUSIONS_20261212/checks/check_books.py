"""One exact affine check, not a search over trajectories."""
def inputs(z):
    s = 8 + 2**23*z
    t = 7437170461 + 2**34*s
    h = (t-29)//256
    q = 19602470139 + 2**24*3**19*z
    a = 4263796224349549688+9849372385059274752*s
    c = 3461478781910777610+7996018508417728512*s
    b = 131665394 + 1162261467*h
    w = 7109931200+62762119218*h
    d = 4*3**14*q-2
    e = (3**12*q-3)//4
    A = 3**25*q-1
    B = (3*(27*d+20)+2)//4
    L = 701481248482113043244+4*3**55*z
    R = 146662302950765+4*3**41*z
    if not (29+256*h==t and 27*a+20==10094780+15479341056*t and b+1==2**25*q and q%2 and 4*e+3==3**12*q and 0<e<d<c<a and L+4478041==3**14*R):
        raise ValueError('bad origin or affine pair')
    v = dict(t=t,h=h,q=q,a=a,c=c,b=b,w=w,d=d,e=e,A=A,B=B,L=L,R=R)
    for i in 'acdew':
        v['X'+i]=3*v[i]+2
        v['Y'+i]=27*v[i]+20
    return v

def trace(x,n):
    y,o,b,word=x,0,0,''
    for i in range(n):
        if y%2:
            y=(3*y+1)//2
            o+=1
            b=3*b+2**i
            word+='O'
        else:
            y//=2
            word+='E'
        if 2**(i+1)*y!=3**o*x+b: raise ValueError('bad prefix')
    return y,o,b,word

rows=[('Ya','Yw',25),('Yw','Yc',7),('Ya','Yc',32),('Xa','b',26),('b','A',25),('Xa','A',51),('A','L',22),('Xe','R',20),('Xd','Ye',4),('Yd','B',2),('Xc','B',19)]
if __name__=='__main__':
    v,v1=inputs(0),inputs(1)
    for i in v:
        print(i,v[i],v1[i]-v[i], 'mod24',v[i]%24)
    for x,y,n in rows:
        dy,o,b,word=trace(v[x],n)
        k,r=divmod(v1[x]-v[x],2**n)
        if r or dy!=v[y] or 3**o*k!=v1[y]-v[y]: raise ValueError((x,y,n))
        print(x,y,n,o,b,k,word)
    for x,n in [('A',36),('Xe',34)]:
        print('z=0',x,n,*trace(v[x],n))
