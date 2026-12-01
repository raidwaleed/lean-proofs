# Certificates and local checks for SixthPowersGcd.lean (p = 6), via sympy.
# Notation: a = F_{k-1}, b = F_k, shift G_{n+k} = a G_n + b G_{n+1}; Cassini a^2 + a b - b^2 = eps.
import sympy as sp, json, itertools
a,b,Y,Yp,e=sp.symbols('a b Y Yp e')
P=6
Psi=lambda X,Z: -4*X**6+2*X**5*Z+5*X**4*Z**2-5*X**2*Z**4+2*X*Z**5
x,y=sp.symbols('x y')
assert sp.expand(Psi(y,x+y)-Psi(x,y)-4*x**6)==0
L=lambda t: str(sp.expand(t)).replace('**','^')
cas=a**2+a*b-b**2-1          # Cassini for even k (eps = 1)
out={}
# E: D = (a Y + b Yp)^6 - Y^6 = b*E  modulo cas (even k)
Dpoly=sp.expand((a*Y+b*Yp)**6-Y**6)
E=sp.expand((b-a)*(a**4+a**2+1)*Y**6 + sp.cancel(sp.expand(Dpoly-(a**6-1)*Y**6)/b))
q_,r_=sp.div(sp.expand(Dpoly-b*E),cas,a)   # Dpoly - b E = cas * M
assert sp.expand(Dpoly-b*E-cas*q_)==0 and r_==0
out['E']=L(E); out['E_M']=L(q_)
# H: 4 W0 = Psi(aY0+bY1, aY1+b(Y0+Y1)) - Psi(Y0,Y1) = b*H  modulo cas
Y0,Y1=sp.symbols('Y0 Y1')
T=sp.expand(Psi(a*Y0+b*Y1,a*Y1+b*(Y0+Y1))-Psi(Y0,Y1))
for nm,(v0,v1) in (("F",(0,1)),("L",(2,1))):
    Tn=sp.expand(T.subs({Y0:v0,Y1:v1}))
    # Tn = (a^6 - 1) Psi(Y) + b*K ; a^6-1 = b(b-a)(a^4+a^2+1) + cas*(...)
    K=sp.cancel(sp.expand(Tn-(a**6-1)*Psi(v0,v1))/b)
    H=sp.expand((b-a)*(a**4+a**2+1)*Psi(v0,v1)+K)
    Mq,Mr=sp.div(sp.expand(Tn-b*H),cas,a); assert Mr==0 and sp.expand(Tn-b*H-cas*Mq)==0
    out['H_'+nm]=L(H); out['H_M_'+nm]=L(Mq)
    # local checks
    Hz=sp.Poly(H,a,b)
    def Hv(A,B,m): return int(H.subs({a:A,b:B}))%m
    # q=3: H(a,0) unit mod 3 when a^2 = 1 mod 3
    print(nm,"q=3 H(a,0) mod 3 for a=1,2:",[Hv(A,0,3) for A in (1,2)])
    # q=2: H = 2 mod 4 when a odd, 8 | b, and cassini mod 32
    vals=set()
    for A in range(32):
        for B in range(0,32,8):
            if (A*A+A*B-B*B-1)%32==0 and A%2: vals.add(Hv(A,B,4))
    print(nm,"q=2 H mod 4 (a odd, 8|b, Cassini mod 32):",vals)
    # q=5: H mod 5 when Cassini mod 5 (any b)
    print(nm,"q=5 H mod 5 over Cassini pairs:",sorted({Hv(A,B,5) for A in range(5) for B in range(5) if (A*A+A*B-B*B-1)%5==0}))
# E checks
def Ev(A,B,y_,yp_,m): return int(E.subs({a:A,b:B,Y:y_,Yp:yp_}))%m
print("F q=5: E(a,0,Y=1,Yp=1) mod 5, a=+-1:",[Ev(A,0,1,1,5) for A in (1,4)])
print("L q=5: E mod 5 with Yp=3Y, all Cassini pairs:",sorted({Ev(A,B,y_,(3*y_)%5,5) for A in range(5) for B in range(5) for y_ in range(5) if (A*A+A*B-B*B-1)%5==0}))
print("L q=5: v5(E_0)=1? E(a,b,2,1) mod 25 over Cassini pairs mod 25:",sorted({Ev(A,B,2,1,25) for A in range(25) for B in range(25) if (A*A+A*B-B*B-1)%25==0}))
print("q=2: E(a,b,Y,Yp) mod 2 for a odd, b even:",sorted({(y_,Ev(A,B,y_,yp_,2)) for A in (1,3) for B in (0,2) for y_ in (0,1) for yp_ in (0,1)}))
# coefficient rows (Fib and Lucas): D_n for n = 0..6 in unknowns u0 = a^6-1, u_j = a^{6-j} b^j
for nm,Ys in (("F",[0,1,1,2,3,5,8,13]),("L",[2,1,3,4,7,11,18,29])):
    M=sp.Matrix([[ (Ys[n]**6 if j==0 else sp.binomial(6,j)*Ys[n]**(6-j)*Ys[n+1]**j) for j in range(7)] for n in range(7)])
    d=M.det(); adj=M.adjugate()
    import math
    r0=[int(v) for v in adj.row(0)]; r1=[int(v) for v in adj.row(1)]
    g0=math.gcd(*r0,int(d)); g1=math.gcd(*r1,int(d))
    out['coef0_'+nm]=[int(d)//g0,[v//g0 for v in r0]]; out['coef1_'+nm]=[int(d)//g1,[v//g1 for v in r1]]
    print(nm,"row a^6-1: det",int(d)//g0,sp.factorint(int(d)//g0)," row a^5 b: det",int(d)//g1,sp.factorint(int(d)//g1))
json.dump(out,open('certs6.json','w'),indent=0)
