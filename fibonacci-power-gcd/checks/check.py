# Exhaustive check of the conjectured formulas for
#   G_F(k) = gcd over all n >= 0 of sum_{i=n}^{n+k-1} F_i^3   (and Lucas analogue G_L)
# against  base(k) * 3^[8|k] / 2^[6|k], where base(k) is the gcd of all sums of k
# consecutive Fibonacci (resp. Lucas) numbers.
# The window sums of cubes satisfy a linear recurrence of order 4 with characteristic
# polynomial (x^2-4x-1)(x^2+x-1), constant term +-1, so the gcd of ALL terms equals the gcd
# of any 4 consecutive terms.  We use 12 consecutive terms for safety and also compare with a
# brute-force gcd over n < 400 for small k.
from math import gcd
from functools import reduce
import sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 400
N=K+40
F=[0,1]; L=[2,1]
for i in range(2,N+450): F.append(F[-1]+F[-2]); L.append(L[-1]+L[-2])
def G(seq,k,p,terms=12):
    pre=[0]
    for i in range(k+terms+2): pre.append(pre[-1]+seq[i]**p)
    return reduce(gcd,(pre[n+k]-pre[n] for n in range(terms)))
def brute(seq,k,p,nmax=400):
    return reduce(gcd,(sum(seq[i]**p for i in range(n,n+k)) for n in range(nmax)))
bad=[]
for k in range(1,K+1):
    for name,seq in (("F",F),("L",L)):
        base=G(seq,k,1); g=G(seq,k,3)
        pred=base*(3 if k%8==0 else 1)
        if k%6==0:
            if pred%2: bad.append((name,k,"odd base")); continue
            pred//=2
        if g!=pred: bad.append((name,k,g,pred))
        if k<=40 and brute(seq,k,3)!=g: bad.append((name,k,"brute mismatch"))
print("checked k=1..%d; mismatches: %s"%(K,bad[:10] if bad else "none"))
print("Fib cubes k=1..24:",[G(F,k,3) for k in range(1,25)])
print("Luc cubes k=1..24:",[G(L,k,3) for k in range(1,25)])
print("Fib plain k=1..24:",[G(F,k,1) for k in range(1,25)])
print("Luc plain k=1..24:",[G(L,k,1) for k in range(1,25)])
