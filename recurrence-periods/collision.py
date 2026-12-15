"""Numerical check of the limiting collision calculation only.
Samples the GEM(1) stick-breaking model with independent prime marks.
It does not test any prime-distribution theorem or any finite-X error.
"""
from random import Random
from math import log,log1p,sqrt,prod
from bisect import bisect_left
from sympy import primerange
import sys
rng=Random(192143)
N=int(sys.argv[1]) if len(sys.argv)>1 else 20000
cuts=[5,31,251,2053,20011,200003]
ps=list(primerange(3,max(cuts)+1))
b=[p/(p*p-1) for p in ps]
cs=[];tail=0.
for z in b:
    tail-=log1p(-z);cs.append(tail)
def tags():
    # Locate the next success by inverting the product of failure probabilities.
    origin=0.;out=[]
    while True:
        j=bisect_left(cs,origin+rng.expovariate(1.0))
        if j==len(cs):return out
        out.append(ps[j]);origin=cs[j]
def trial():
    v=1.;w=[]
    while v>1e-11:
        u=v*rng.random()
        w.append((v-u,tags()))
        v=u
    w.sort(reverse=True)
    for B in cuts:
        z={}
        for h,c in w:
            key=tuple(t for t in c if t<=B)
            z[key]=z.get(key,0.)+h
        vals=sorted(z.values(),reverse=True)+[0.]*(len(w)-len(z))
        yield sum(abs(x-y) for (x,_),y in zip(w,vals))
m=[0.]*len(cuts);sq=m.copy()
for _ in range(N):
    for i,v in enumerate(trial()):m[i]+=v;sq[i]+=v*v
print('Limiting-model simulation only. Samples:',N)
print('B     loss      std.error   upper bound     loss/C_B     target')
for B,s,v in zip(cuts,m,sq):
    c=prod(z*z+(1-z)**2 for z,p in zip(b,ps) if p<=B)
    print('%6d %.6f   %.6f    %.6f      %.5f      %.5f'%(B,s/N,sqrt(max(0,v/N-(s/N)**2)/(N-1)),2*log(2)*c,s/N/c,2*log(2)))
