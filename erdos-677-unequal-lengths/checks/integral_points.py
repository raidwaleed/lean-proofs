# Integral points (Sage) on the four curves of Theorem 1, from the PARI generators.
from sage.all__sagemath_schemes import *
from sage.schemes.elliptic_curves.constructor import EllipticCurve
from sage.rings.rational_field import QQ
data = {
 "c=2 (4,2): Y^2=S^3-20S^2+68S": ([0,-20,0,68,0], [(2,8),(18,24)]),
 "c=6 (4,2): Y^2=S^3-60S^2+1188S": ([0,-60,0,1188,0], [(54,216),(6,-72)]),
 "(3,2) even n: Y^2+Y=y^3-y": ([0,0,1,-1,0], [(0,-1)]),
 "(3,2) odd n: Y^2=X^3-4X+4": ([0,0,0,-4,4], [(2,-2)]),
}
for name,(a,g) in data.items():
    E = EllipticCurve(QQ,a); B=[E(p) for p in g]
    print("==",name, "conductor",E.conductor(), "regulator of basis", E.regulator_of_points(B))
    pts = E.integral_points(mw_base=B, both_signs=True)
    print(" #integral:",len(pts)); print(" ",sorted((int(P[0]),int(P[1])) for P in pts))
