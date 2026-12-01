# Numerical checks of the intermediate lemmas used in PROOF.md.
# Notation: k>=1, a=F_{k-1}, b=F_k, eps=(-1)^k, S0 = sum_{i<k} X_i^3, D_n = X_{n+k}^3 - X_n^3.
from math import gcd
from functools import reduce
import itertools, sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 400
F=[0,1]; L=[2,1]
for i in range(2*N+50): F.append(F[-1]+F[-2]); L.append(L[-1]+L[-2])
def win(X,k,n): return sum(X[i]**3 for i in range(n,n+k))
def v(p,x):
    if x==0: return 99
    c=0
    while x%p==0: x//=p; c+=1
    return c
ok=True
def check(cond,msg):
    global ok
    if not cond: ok=False; print("FAIL",msg)
for k in range(1,N+1):
    a,b,eps=F[k-1],F[k],(-1)**k
    # shift identities
    for n in range(6):
        check(F[n+k]==a*F[n]+b*F[n+1],("Fshift",k,n)); check(L[n+k]==a*L[n]+b*L[n+1],("Lshift",k,n))
    check(a*(a+b)-b*b==eps,("Cassini",k))
    SF=win(F,k,0); SL=win(L,k,0)
    check(2*SF==a*b*b+eps*(b-a)+1,("SF identity",k))
    # Lucas identity found below (Lfit) is checked separately
    gF=gcd(F[k+1]-1,F[k+2]-1); gL=gcd(L[k+1]-1,L[k+2]-3)
    check(gF==gcd(b,a-1),("gF alt",k)); check(gL==gcd(L[k]-2,L[k+1]-1),("gL alt",k))
    GF=reduce(gcd,[win(F,k,n) for n in range(4)]); GL=reduce(gcd,[win(L,k,n) for n in range(4)])
    # all-windows = first four (spot-check 30 windows)
    check(GF==reduce(gcd,[win(F,k,n) for n in range(30)]),("4win F",k)) if k<=120 else None
    check(GL==reduce(gcd,[win(L,k,n) for n in range(30)]),("4win L",k)) if k<=120 else None
    for name,g,G in (("F",gF,GF),("L",gL,GL)):
        pred=g*(3 if g%3==0 else 1)//(2 if g%4==0 else 1)
        check(G==pred,("main g-form",name,k,G,pred))
        pred2=g*(3 if k%8==0 else 1)//(2 if k%6==0 else 1)
        check(G==pred2,("main k-form",name,k))
        check((g%3==0)==(k%8==0),("3|g iff 8|k",name,k)); check((g%4==0)==(k%6==0),("4|g iff 6|k",name,k))
        if k%2: check(g%4!=0,("odd k: 4 not | g",name,k))
    # valuation lemmas: v_p(D_n) = v_p(Z_n) (p=2 Y odd; p=5 Lucas) and v_3(D_n)=v_3(Z_n)+1 if 3|Z_n
    for name,X,ns in (("F",F,(1,2)),("L",L,(0,1))):
        for n in ns:
            Z=X[n+k]-X[n]; D=X[n+k]**3-X[n]**3
            if X[n]%2: check(v(2,D)==v(2,Z),("v2",name,k,n))
            if X[n]%3 and X[n+k]!=X[n]: check(v(3,D)==(v(3,Z)+1 if Z%3==0 else 0),("v3",name,k,n))
    for n in range(4):
        Z=L[n+k]-L[n]; D=L[n+k]**3-L[n]**3; check(v(5,D)==v(5,Z),("v5 Lucas",k,n))
    # 2-adic identity (k even): (a+1)(b-a+1) = b(2a+1-b)
    if k%2==0: check((a+1)*(b-a+1)==b*(2*a+1-b),("2adic id",k))
    # mod 4 facts: k = 3 mod 6 -> a=1,b=2 mod 4 ; k=0 mod 6 -> a=1, b=0 mod 4
    if k%6==3: check(a%4==1 and b%4==2,("mod4 k=3(6)",k))
print("lemma checks k=1..%d:"%N, "all OK" if ok else "FAILURES")

# ---- further lemma checks (PROOF.md numbering) ----
ok2=True
def chk(c,m):
    global ok2
    if not c: ok2=False; print("FAIL",m)
Psi=lambda x,y:3*x*y*y-3*x**3-y**3
c=lambda x,y:y*y-x*y-x*x
for name,X,c0 in (("F",F,1),("L",L,-5)):
    chk(c(X[0],X[1])==c0,("c0",name))
    for k in range(1,N+1):
        Z=[X[n+k]-X[n] for n in range(5)]
        # Lemma 3 (sum identity) and Lemma 4 (invariant)
        chk(2*win(X,k,0)==Psi(X[k],X[k+1])-Psi(X[0],X[1]),("L3",name,k))
        chk(c(X[k],X[k+1])==(-1)**k*c0,("L4",name,k))
        # Lemma 6 residue facts
        chk((Z[0]%2==0 and Z[1]%2==0)==(k%3==0),("L6i",name,k))
        chk((Z[0]%3==0 and Z[1]%3==0)==(k%8==0),("L6ii",name,k))
        if k%6==3: chk(Z[0]%4==2 and Z[2]%4==0,("L6iii",name,k))
        g=gcd(Z[0],Z[1])
        # Lemma 7: if 2^e | g (e>=1): 2^e | W0  <=>  2^(e+1) | Z0+Z1
        e=1
        while g%(2**e)==0 and e<12:
            chk((win(X,k,0)%(2**e)==0)==((Z[0]+Z[1])%(2**(e+1))==0),("L7",name,k,e))
            if k%2==0: chk(Z[0]%(2**(e+1))==0,("L8",name,k,e))
            e+=1
        # closed forms (Corollary 2) via Guyer-Mbirika table
        G3=reduce(gcd,[win(X,k,n) for n in range(4)])
        if k%4==0: cf=(1 if name=="F" else 5)*F[k//2]*(3 if k%8==0 else 1)//(2 if k%12==0 else 1)
        elif k%4==2: cf=L[k//2]//(2 if k%12==6 else 1)
        else: cf=2 if k%6==3 else 1
        chk(G3==cf,("closed form",name,k,G3,cf))
        if name=="F" and k%2==0:
            DF=gcd(F[k+1]**3-1,F[k+2]**3-1)
            chk(DF==G3*(2 if k%6==0 else 1),("Cor3",k))
# mod 7 table used in Corollary 3: even k, u=F_{k+1}, w=F_{k+2}: never u^3=w^3=1 with u!=w (mod 7)
for k in range(0,16,2):
    u,w=F[k+1]%7,F[k+2]%7
    chk(not(pow(u,3,7)==1 and pow(w,3,7)==1 and u!=w),("mod7",k))
print("further lemma checks k=1..%d:"%N,"all OK" if ok2 else "FAILURES")
