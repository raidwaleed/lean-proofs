# Conjecture (p = 4):  G4_L(k) = gcd(6k, F_k),  G4_F(k) = gcd(6k, F_k) / 5^[5 | k].
from math import gcd
from functools import reduce
import sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 1000
F=[0,1];L=[2,1]
for i in range(K+40): F.append(F[-1]+F[-2]); L.append(L[-1]+L[-2])
def G(X,k,p,W=18):
    pre=[0]
    for i in range(k+W+2): pre.append(pre[-1]+X[i]**p)
    return reduce(gcd,(pre[n+k]-pre[n] for n in range(W)))
bad=[]
for k in range(1,K+1):
    c=gcd(6*k,F[k])
    if G(L,k,4)!=c: bad.append(('L',k))
    if G(F,k,4)!=c//(5 if k%5==0 else 1): bad.append(('F',k))
    if k<=60:   # brute force over 300 windows as an extra check
        for X in (F,L):
            if reduce(gcd,(sum(X[i]**4 for i in range(n,n+k)) for n in range(300)))!=G(X,k,4): bad.append(('brute',k))
print("p=4 conjecture, k=1..%d: %s"%(K,"no mismatches" if not bad else bad[:10]))
