# Cross-check for E_{4,6}: second model and basis, and a point search on the eight descent quartics.
from sage.all__sagemath_schemes import *
from sage.schemes.elliptic_curves.constructor import EllipticCurve
from sage.rings.rational_field import QQ
import cypari2
pari=cypari2.Pari(); pari.allocatemem(10**9)
print("pari has ellintegralpoints:", 'ellintegralpoints' in dir(pari))
# (a) different model and different basis: short Weierstrass y^2=x^3-12x+7760 (x=S-20); basis from fresh ellrank
for name,a,sh in [("c6 short model",[0,0,0,-12,7760],20)]:
    Ep=pari.ellinit(a); r=pari.ellrank(Ep)
    print(name,"ellrank",r)
    E=EllipticCurve(QQ,a)
    gens=[E(QQ(str(pari.component(p,1))),QQ(str(pari.component(p,2)))) for p in r[3]]
    print(" fresh basis (shifted model):",gens," reg",E.regulator_of_points(gens))
    pts=E.integral_points(mw_base=gens,both_signs=True)
    xs=sorted({int(P[0])+sh for P in pts}); print(" integral S=x+20:",xs,len(pts),"points")
# (b) quartics v^2 = d u^4 - 60 u^2 + 1188/d : rational points search with PARI (independent of the elliptic-curve machinery)
for d in [1,2,3,6,11,22,33,66]:
    f=pari('%d*x^4-60*x^2+%d'%(d,1188//d))
    pts=pari.hyperellratpoints(f,3000,0)   # |x|<=2000 numerators/denominators bound
    print(" d=%d quartic: #pts found(H<=3000)=%d, integral |u| values:"%(d,len(pts)),sorted({abs(int(p[0])) for p in pts if pari.denominator(p[0])==1}))
