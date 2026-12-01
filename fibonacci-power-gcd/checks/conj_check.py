# Tests of the printed Mbirika-Spilker cube conjectures (Question 6.1) and of variants.
# G3(X,k) = gcd of all sums of k consecutive cubes (computed from 12 consecutive windows; the
# window sums satisfy an order-4 recurrence with constant term -1, so 4 suffice).
from math import gcd
from functools import reduce
import sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 1000
F=[0,1]; L=[2,1]
for i in range(K+40): F.append(F[-1]+F[-2]); L.append(L[-1]+L[-2])
def G3(X,k):
    pre=[0]
    for i in range(k+16): pre.append(pre[-1]+X[i]**3)
    return reduce(gcd,(pre[n+k]-pre[n] for n in range(12)))
def test(name,X,c2,swap):
    fails=[]
    for k in range(2,K+1,2):
        D=gcd(X[k+1]**3-1, X[k+2]**3-c2)
        half = (k%6==0) if swap else (k%6!=0)
        g=G3(X,k)
        ok = (D == 2*g) if half else (D == g)   # exact integer comparison (no float division)
        if not ok: fails.append((k,g,D))
    print(f"{name:42s} even k<= {K}: {len(fails)} failures; first: {fails[:4]}")
    return fails
test("F printed (D_F, half iff 6∤k)",F,1,False)
test("F cases swapped (half iff 6|k) = Cor. 3",F,1,True)
test("L printed (-9, half iff 6∤k)",L,9,False)
test("L cases swapped, -9",L,9,True)
test("L printed shape with -27",L,27,False)
fl=test("L cases swapped, -27",L,27,True)
print("examples (k, true value, gcd(L^3_{k+1}-1, L^3_{k+2}-27)):",[f for f in fl if f[0] in (6,22,24)])
