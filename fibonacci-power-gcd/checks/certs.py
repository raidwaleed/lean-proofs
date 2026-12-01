# Generates the polynomial certificates used in FourthPowersGcd.lean (run with sympy).
# Relations: cas := a^2+a*b-b^2-e = 0 (Cassini), e2 := e^2-1 = 0.
import sympy as sp
a,b,e,Y,Yp=sp.symbols('a b e Y Yp')
c=a**2+a*b-b**2
cas=c-e; e2=e**2-1
BF=lambda A,B,E:(2*A+B)*((2*B-A)**2+2*E)+4*E*(2*B-A)
BL=lambda A,B,E:(2*A+B)*((2*B-A)**2+2*E)-4*E*(2*B-A)
def split(expr):
    """expr = cas*U + e2*V + R  with R a polynomial in a,b reduced mod (c^2-1) (deg_a<4)."""
    expr=sp.expand(expr)
    at_c=sp.expand(expr.subs(e,c))
    U1=sp.expand(sp.cancel((expr-at_c)/(e-c)))   # expr = at_c + (e-c)*U1 = at_c - cas*U1
    q2,R=sp.div(at_c,sp.expand(c**2-1),a,b)        # at_c = q2*(c^2-1)+R
    # c^2-1 = e2 + cas*(2e+cas)  [since c = e+cas]
    U=sp.expand(q2*(2*e+cas)-U1); V=sp.expand(q2)
    assert sp.expand(cas*U+e2*V+R-expr)==0
    return U,V,sp.expand(R)
def L(p): return str(sp.expand(p)).replace('**','^')
res={}
for name,expr in [('fibstep',6+(a+b)*BF(b,a+b,-e)-b*BF(a,b,e)-25*b**4),
                  ('lucstep',6+(a+b)*BL(b,a+b,-e)-b*BL(a,b,e)-(2*a+b)**4),
                  ('DbE',(a*Y+b*Yp)**4-Y**4-b*((b-a)*(a**2+e)*Y**4+4*a**3*Y**3*Yp+6*a**2*b*Y**2*Yp**2+4*a*b**2*Y*Yp**3+b**3*Yp**4))]:
    U,V,R=split(expr); assert R==0,(name,R); res[name]=(U,V)
def T(u,v): return (sp.expand(a*u+b*v), sp.expand(b*u+(a+b)*v))
u,v=0,1
for t in range(5): u,v=T(u,v)
b5,a5=u,sp.expand(v-u)
P5=sp.expand(sp.cancel(b5/b)); U,V,R=split(P5); res['P5']=(U,V,R)
print("P5 = cas*U+e2*V+R, R =",sp.factor(R))
Q=sp.expand(sp.cancel(sp.expand(b5*BF(a5,b5,e)-5*b*BF(a,b,e))/b)); U,V,R=split(Q); res['Q']=(U,V,R)
pr=sp.Poly(R,b); cs={m[0]:co for m,co in zip(pr.monoms(),pr.coeffs())}
print("Q remainder by powers of b:",{k:sp.factor(v) for k,v in sorted(cs.items())})
print("b^0 part div 125:",all(x%125==0 for x in sp.Poly(cs.get(0,0),a).coeffs()),"  b^1 part div 5:",all(x%5==0 for x in sp.Poly(cs.get(1,0),a).coeffs()))
print("term counts:",{k:[len(sp.Add.make_args(x)) for x in v] for k,v in res.items()})
import json
json.dump({k:[L(x) for x in v] for k,v in res.items()}|{'b5':L(b5),'a5':L(a5)},open('certs.json','w'),indent=0)

# ---- coefficient argument: integer combinations of D_0..D_4 ----
for nm,Ys in (("F",[0,1,1,2,3,5]),("L",[2,1,3,4,7,11])):
    Mx=sp.Matrix([[Ys[n]**4,4*Ys[n]**3*Ys[n+1],6*Ys[n]**2*Ys[n+1]**2,4*Ys[n]*Ys[n+1]**3,Ys[n+1]**4] for n in range(5)])
    d=Mx.det(); adj=Mx.adjugate()
    lam=[int(x) for x in adj.row(0)]; mu=[int(x) for x in adj.row(1)]
    g=sp.igcd(*lam,*mu,int(d)); 
    print(nm,"det",d,"lam",lam,"mu",mu)
    res['coef_'+nm]=(d,lam,mu)
# ---- B_L mod 5 certificate: BL - 2a*cas - 10 e a = b*M
M=sp.expand(sp.cancel(sp.expand(BL(a,b,e)-2*a*cas-10*e*a)/b)); print("BL M =",L(M))
F=[0,1]
for i in range(60): F.append(F[-1]+F[-2])
print("sum_{i<5} F^4 =",sum(F[i]**4 for i in range(5)),"; sum_{i<25} F^4 mod 25 =",sum(F[i]**4 for i in range(25))%25, " F24,F25 =",F[24],F[25])
json.dump({k:([L(x) for x in v] if k not in ('coef_F','coef_L') else [str(v[0]),v[1],v[2]]) for k,v in res.items()}|{'b5':L(b5),'a5':L(a5),'BLM':L(M)},open('certs.json','w'),indent=0)
