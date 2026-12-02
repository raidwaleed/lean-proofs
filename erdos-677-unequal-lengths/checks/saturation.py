# full saturation of the PARI/LMFDB generators: CPS lower height bound + Hermite index bound + PARI ellsaturation up to bound
from sage.all__sagemath_schemes import *
from sage.schemes.elliptic_curves.constructor import EllipticCurve
from sage.rings.rational_field import QQ
import math, cypari2
pari=cypari2.Pari(); pari.allocatemem(10**9)
data = {
 "c=2 Y^2=S^3-20S^2+68S": ([0,-20,0,68,0], [(2,8),(18,24)]),
 "c=6 Y^2=S^3-60S^2+1188S": ([0,-60,0,1188,0], [(54,216),(6,-72)]),
 "(3,2) even Y^2+Y=y^3-y": ([0,0,1,-1,0], [(0,-1)]),
 "(3,2) odd Y^2=X^3-4X+4": ([0,0,0,-4,4], [(2,-2)]),
}
for name,(a,g) in data.items():
    E=EllipticCurve(QQ,a); B=[E(p) for p in g]; r=len(B)
    Rg=E.regulator_of_points(B)
    lam=E.height_function().min(0.01,8)
    gr={1:1.0,2:4/3}[r]
    pb=math.sqrt(gr*float(Rg)/float(lam)**r)
    print("==",name,flush=True)
    print("  regulator of basis %.6f ; rigorous lower bound for heights of infinite-order points lambda=%.6f ; actual min height among basis %.6f"%(Rg,lam,min(float(P.height()) for P in B)),flush=True)
    print("  Hermite: any prime p dividing [E(Q)/tors : <basis>] satisfies p <= %.3f"%pb,flush=True)
    Ep=pari.ellinit(a)
    gens=[pari('[%d,%d]'%(x,y)) for x,y in g]
    P=int(pb)+1
    sat=pari.ellsaturation(Ep,gens,P)
    print("  PARI ellsaturation at all primes <= %d: output gens %s"%(P,sat), flush=True)
    # index = 1 iff output lattice has the same regulator
    Es=EllipticCurve(QQ,a); Bs=[Es([QQ(str(pari.component(s,1))),QQ(str(pari.component(s,2)))]) for s in sat]
    print("  regulator after saturation %.6f  (index^2 = %.4f)"%(Es.regulator_of_points(Bs), float(Rg/Es.regulator_of_points(Bs))),flush=True)
