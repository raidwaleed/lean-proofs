"""Exact period, numerator lcm and values for odd-power window quotients.
Python 3.10+, sympy. Run python3 periods.py 1 1 3 5 20 or python3 periods.py --test.
"""
from math import gcd, lcm, comb, prod
from fractions import Fraction
from sympy import divisors, factorint, n_order
from SeedCorrectionChecks import Oracle, vp, mm

def tau(a,p):
    I=[[1,0],[0,1]]
    def identity(n):
        M=[[0,1],[1,a%p]]
        T=I
        while n:
            if n&1: T=mm(T,M,p)
            M=mm(M,M,p)
            n//=2
        return T==I
    w=p*(p*p-1)
    for q in factorint(w):
        while w%q==0 and identity(w//q):w//=q
    while w%p==0:w//=p
    return w

def exceptional(a,x,y,t,p,e,U):
    z=tau(a,p)
    def bounds(r):
        b=0
        while p**b<=r:b+=1
        b+=int(p==2)
        return b+e+vp(r,p)+sum((r+1-i)*vp(U[i],p) for i in range(1,r+1))
    D=max(bounds(t),bounds(1))
    L=z*p**D
    ds=list(map(int,divisors(L)))
    cap=D+8
    while True:
        try:
            g,h=[Oracle(a,x,y,r,p,cap,L.bit_length()) for r in (t,1)]
            v={d:g.value(d)-h.value(d) for d in ds}
            break
        except AssertionError as err:
            if not err.args or err.args[0][0]!='valuation cap saturated':raise
            cap*=2
    period=L
    for q in factorint(L):
        while period%q==0 and all(v[d]==v[gcd(d,period//q)] for d in ds):
            period//=q
    return period,max(0,max(v.values())),lambda k:v[gcd(k,L)]

def solve(a,x,y,t):
    assert all(type(n)==int for n in (a,x,y,t)) and a>=1 and t>=3 and t%2==1
    c=gcd(x,y)
    if not c: raise ValueError('zero seed')
    x//=c;y//=c
    N=abs(y*y-a*x*y-x*x)
    U,V=[0,1],[2,a]
    for i in range(2,t+1):
        U.append(a*U[-1]+U[-2]);V.append(a*V[-1]+V[-2])
    bad=set(factorint(t))
    for z in U[1:]+V[1::2]:bad.update(factorint(z))
    primes=factorint(N)
    P=1;H=c**(t-1);components={}
    for p in sorted(bad|set(primes)):
        e=primes.get(p,0)
        if p in bad:
            period,h,v=exceptional(a,x,y,t,p,e,U)
        else:
            d=int(n_order(y*pow(x,-1,p)%p,p))
            if gcd(t,d)==1:continue
            m=p**e
            period=int(n_order(y*pow(x,-1,m)%m,m));h=e
            def v(k,p=p,d=d,m=m):
                if k%d==0:return 0
                return vp(gcd(m,pow(y,k*t,m)-pow(x,k*t,m)),p)
        P=lcm(P,period);H*=p**h
        components[p]=v
    def evaluate(k):
        if k<1:raise ValueError('length')
        r=Fraction(c**(t-1))
        for p,v in components.items():r*=Fraction(p)**v(k)
        return r
    return P,H,evaluate

def brute(a,x,y,t,k):
    f=[x,y]
    for _ in range(k+t):f.append(a*f[-1]+f[-2])
    def G(r):return gcd(*(sum(z**r for z in f[i:i+k]) for i in range(r+1)))
    return Fraction(G(t),G(1))

def test():
    n=0;full=0
    for a in (1,2,3):
        for x,y in ((0,1),(1,0),(1,3),(1,4),(2,-3),(2,4)):
            for t in (3,5,7,9,15):
                P,H,v=solve(a,x,y,t)
                for k in range(1,61):
                    assert v(k)==brute(a,x,y,t,k)==v(k+P),(a,x,y,t,k)
                    n+=1
                if P<=250:
                    w=[brute(a,x,y,t,k) for k in range(1,2*P+1)]
                    assert w[:P]==w[P:]
                    assert all(w[:P]!=w[d:P+d] for d in divisors(P) if d<P)
                    assert lcm(*(z.numerator for z in w))==H
                    full+=1
    print(n,'value checks,',full,'full double cycles')
    for case in [(1,0,1,3),(2,0,1,3),(1,1,10235,3),(1,1,3,5),(1,1,4,7),(1,2,-3,15)]:
        P,H,v=solve(*case)
        print(case,'P',P,'H',H,'R(10)',v(10),'R(20)',v(20))

if __name__=='__main__':
    import sys
    if sys.argv[1:]==['--test']:test()
    else:
        a,x,y,t,*ks=map(int,sys.argv[1:])
        P,H,v=solve(a,x,y,t)
        print('least period',P,'numerator lcm',H)
        for k in ks:print(k,v(k))
