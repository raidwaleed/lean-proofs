# Certificates for SeventhPowersGcd.lean (sympy). Prints Lean-ready polynomials and checks them.
import sympy as sp, json, math
x,xp,y,yp,z0,z1=sp.symbols('x xp y yp z0 z1')
P=7
# Psi_7: least c with Psi(y, x+y) - Psi(x, y) = c x^7
a=sp.symbols('a0:%d'%(P+1))
Psi=lambda X,Y: sum(a[j]*X**(P-j)*Y**j for j in range(P+1))
eqs=sp.Poly(sp.expand(Psi(y,x+y)-Psi(x,y)-x**P),x,y).coeffs()
sol=sp.solve(eqs,a)
den=math.lcm(*[int(sp.Rational(sol[v]).q) for v in a])
co=[int(sol[v]*den) for v in a]; g=math.gcd(*co,den); co=[c//g for c in co]; c=den//g
Ps=lambda X,Y: sum(co[j]*X**(P-j)*Y**j for j in range(P+1))
assert sp.expand(Ps(y,x+y)-Ps(x,y)-c*x**P)==0
print("c =",c,sp.factorint(c)); print("Psi coeffs",co)
L=lambda e:str(sp.expand(e)).replace('**','^')
T=sp.expand(Ps(y+z0,yp+z1)-Ps(y,yp))
gx=sp.diff(Ps(x,xp),x).subs({x:y,xp:yp}); gy=sp.diff(Ps(x,xp),xp).subs({x:y,xp:yp})
Pm=sp.Poly(sp.expand(T-gx*z0-gy*z1),z0,z1)
r00=r01=r11=0
for (i,j),cf in zip(Pm.monoms(),Pm.coeffs()):
    t=cf*z0**i*z1**j
    if i>=2: r00+=sp.expand(t/z0**2)
    elif i==1: r01+=sp.expand(t/(z0*z1))
    else: r11+=sp.expand(t/z1**2)
assert sp.expand(gx*z0+gy*z1+z0**2*r00+z0*z1*r01+z1**2*r11-T)==0
assert r01.free_symbols<= {y,yp,z1} and r11.free_symbols<={y,yp,z1}
for nm,Y in (("F",(0,1)),("L",(2,1))):
    GX=int(gx.subs({y:Y[0],yp:Y[1]})); GY=int(gy.subs({y:Y[0],yp:Y[1]}))
    cx,cy=(-Y[1]-2*Y[0],2*Y[1]-Y[0]); det=GX*cy-GY*cx
    print(nm,"grad",GX,GY,"parity",GX%2,GY%2,"mod7",GX%7,GY%7,"det",det,sp.factorint(det))
print("gx all coeffs div by 7:",all(int(cf)%7==0 for cf in sp.Poly(gx,y,yp).coeffs()),
      "gy:",all(int(cf)%7==0 for cf in sp.Poly(gy,y,yp).coeffs()))
# coefficient row for x*xp^6
pts=[(1,0),(0,1),(1,1),(1,2),(2,3),(3,5),(5,8),(8,13)]
Mx=sp.Matrix([[sp.binomial(P,j)*s**(P-j)*t**j for j in range(P+1)] for (s,t) in pts])
d=Mx.det(); mu=[int(v) for v in Mx.adjugate().row(6)]
gg=math.gcd(*mu,int(d)); mu=[m//gg for m in mu]; d=int(d)//gg
Ds=[sp.expand((s*x+t*xp)**P-(s*y+t*yp)**P) for (s,t) in pts]
assert sp.expand(sum(m*D for m,D in zip(mu,Ds))-d*(x*xp**6-y*yp**6))==0
print("coef det",d,sp.factorint(d),"mu",mu)
json.dump({'c':c,'psi':co,'gx':L(gx),'gy':L(gy),'r00':L(r00),'r01':L(r01),'r11':L(r11),'det':d,'mu':mu},open('certs7.json','w'),indent=0)
