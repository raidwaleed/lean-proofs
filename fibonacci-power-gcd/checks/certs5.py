# Certificates for FifthPowersGcd.lean (sympy).
import sympy as sp, json
x,xp,y,yp,z0,z1,a,b=sp.symbols('x xp y yp z0 z1 a b')
Psi=lambda X,Y:-15*X**5+30*X**4*Y+20*X**3*Y**2-30*X**2*Y**3-5*X*Y**4+7*Y**5
Q5=lambda Y,Z:5*Y**4+10*Y**3*Z+10*Y**2*Z**2+5*Y*Z**3+Z**4
L=lambda e:str(sp.expand(e)).replace('**','^')
out={}
# split: Psi(x,xp)-Psi(y,yp) = 5*((x-y)*A + (xp-yp)*B) + 7*(xp-yp)*Q5(yp,xp-yp)
rest=sp.expand(Psi(x,xp)-Psi(y,yp)-7*(xp-yp)*Q5(yp,xp-yp))
assert all(c%5==0 for c in sp.Poly(rest,x,xp,y,yp).coeffs())
r5=sp.expand(rest/5)
# r5 vanishes at x=y,xp=yp; write r5 = (x-y)*A + (xp-yp)*B
A=sp.expand(sp.cancel((r5-r5.subs(x,y))/(x-y)))
B=sp.expand(sp.cancel((r5.subs(x,y)-r5.subs({x:y,xp:yp}))/(xp-yp)))
assert sp.expand((x-y)*A+(xp-yp)*B-r5)==0
out['splitA']=L(A); out['splitB']=L(B)
# expansion: Psi(y+z0,yp+z1)-Psi(y,yp) = gx*z0+gy*z1 + z0^2*r00 + z0*z1*r01 + z1^2*r11
T=sp.expand(Psi(y+z0,yp+z1)-Psi(y,yp))
gx=sp.diff(Psi(x,xp),x).subs({x:y,xp:yp}); gy=sp.diff(Psi(x,xp),xp).subs({x:y,xp:yp})
Rm=sp.expand(T-gx*z0-gy*z1)
P=sp.Poly(Rm,z0,z1)
r00=0;r01=0;r11=0
for (i,j),c in zip(P.monoms(),P.coeffs()):
    term=c*z0**i*z1**j
    if i>=2: r00+=sp.expand(term/z0**2)
    elif i==1: r01+=sp.expand(term/(z0*z1))
    else: r11+=sp.expand(term/z1**2)
assert sp.expand(gx*z0+gy*z1+z0**2*r00+z0*z1*r01+z1**2*r11-T)==0
out['gx']=L(gx); out['gy']=L(gy); out['r00']=L(r00); out['r01']=L(r01); out['r11']=L(r11)
print("grad at F:",gx.subs({y:0,yp:1}),gy.subs({y:0,yp:1})," at L:",gx.subs({y:2,yp:1}),gy.subs({y:2,yp:1}))
# coefficient argument combos
for nm,Ys in (("F",[0,1,1,2,3,5,8]),("L",[2,1,3,4,7,11,18])):
    Mx=sp.Matrix([[sp.binomial(5,j)*Ys[n]**(5-j)*Ys[n+1]**j for j in range(6)] for n in range(6)])
    d=Mx.det(); adj=Mx.adjugate()
    lam=[int(v) for v in adj.row(0)]; mu=[int(v) for v in adj.row(1)]
    Ds=[sp.expand((a*Ys[n]+b*Ys[n+1])**5-Ys[n]**5) for n in range(6)]
    assert sp.expand(sum(l*D for l,D in zip(lam,Ds))-d*(a**5-1))==0
    assert sp.expand(sum(l*D for l,D in zip(mu,Ds))-d*a**4*b)==0
    out['coef_'+nm]=[int(d),lam,mu,Ys]
    print(nm,"det",d,sp.factorint(d))
json.dump(out,open('certs5.json','w'),indent=0)
print({k:(v if not isinstance(v,str) else v[:80]) for k,v in out.items()})

# generic coefficient argument in x=G_k, xp=G_{k+1}: points (s,t) for n=0..5
pts=[(1,0),(0,1),(1,1),(1,2),(2,3),(3,5)]
Mx=sp.Matrix([[sp.binomial(5,j)*s**(5-j)*t**j for j in range(6)] for (s,t) in pts])
d=Mx.det(); adj=Mx.adjugate(); mu=[int(v) for v in adj.row(4)]
Ds=[sp.expand((s*x+t*xp)**5-(s*y+t*yp)**5) for (s,t) in pts]
assert sp.expand(sum(m*D for m,D in zip(mu,Ds))-d*(x*xp**4-y*yp**4))==0
out['generic_coef']=[int(d),mu]
print("generic det",d,sp.factorint(d),"mu(row x*xp^4)",mu)
json.dump(out,open('certs5.json','w'),indent=0)
