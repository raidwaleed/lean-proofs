"""Recover relative logarithmic factor sizes using only integer periods and Y=X**2.
python3 recover.py 1000000 3=24 5=60 7=336
python3 recover.py --test
The recovered list is an asymptotic estimate. Finite samples can be inaccurate.
"""
from math import gcd,log,prod,lcm
import sys

def bins(periods):
    """Exact nonempty bin products, without factoring. Keys are frozensets of exponents."""
    out={}
    for ell,period in periods.items():
        assert isinstance(period,int) and period>0
        left=period;new={}
        for key in sorted(out,key=len,reverse=True):
            a=out[key];h=gcd(a,left);left//=h
            if h>1:new[key|{ell}]=h
            if a>h:new[key]=a//h
        if left>1:new[frozenset([ell])]=left
        out=new
    assert prod(out.values())==lcm(*periods.values())
    return out

def estimate(Y,periods):
    assert Y>1
    b=bins(periods)
    masses=[log(n)/log(Y) for n in b.values()]
    return sorted(masses+[max(0.,1.-sum(masses))],reverse=True)

def reference(periods):
    from sympy import factorint
    out={}
    orders={ell:factorint(n) for ell,n in periods.items()}
    for q,e in factorint(lcm(*periods.values())).items():
        for j in range(1,e+1):
            key=frozenset(ell for ell,f in orders.items() if f.get(q,0)>=j)
            out[key]=out.get(key,1)*q
    return out

def test():
    from random import Random
    from periods import solve
    from sympy import factorint
    rng=Random(405)
    for _ in range(1000):
        P={i:rng.randrange(1,20000) for i in range(rng.randrange(1,13))}
        assert bins(P)==reference(P)==bins(dict(reversed(P.items())))
    print('1000 random lists match the independent factorization method and reverse order.')
    for a,x,y in [(1,1,10235),(2,10837,17129),(3,1024,12345)]:
        X=20000
        P={ell:solve(a,x,y,ell)[0] for ell in [3,5,7,11,13]}
        assert bins(P)==reference(P)
        base={ell:solve(a,0,1,ell)[0] for ell in P}
        clean={ell:p//gcd(p,base[ell]) for ell,p in P.items()}
        assert bins(clean)==reference(clean)
        s=sorted((log(p)/log(X**2) for p in factorint(abs(y*y-a*x*y-x*x))),reverse=True)
        print((a,x,y),'periods',P,'estimate',estimate(X**2,P),'baseline-removed',estimate(X**2,clean),'true',s)
    print('Small inputs demonstrate the bin computation, not convergence.')

if __name__=='__main__':
    if sys.argv[1:]==['--test']:test()
    else:
        P=dict(tuple(map(int,w.split('='))) for w in sys.argv[2:])
        print(estimate(int(sys.argv[1]),P))
