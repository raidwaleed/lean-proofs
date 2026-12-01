# Numerical checks of every lemma in PROOF5.md (fifth powers).
import sys, random
from math import gcd
from functools import reduce
K=int(sys.argv[1]) if len(sys.argv)>1 else 500
F=[0,1];L=[2,1]
for i in range(K+40): F.append(F[-1]+F[-2]); L.append(L[-1]+L[-2])
Psi=lambda x,y:-15*x**5+30*x**4*y+20*x**3*y**2-30*x**2*y**3-5*x*y**4+7*y**5
Q5=lambda y,z:5*y**4+10*y**3*z+10*y**2*z**2+5*y*z**3+z**4
c=lambda x,y:y*y-x*y-x*x
def v(p,x):
    if x==0: return 99
    n=0
    while x%p==0: x//=p; n+=1
    return n
ok=True
def chk(cond,msg):
    global ok
    if not cond: ok=False; print("FAIL",msg)
# local lemmas on random integers
random.seed(1)
for _ in range(20000):
    y=random.randint(-10**6,10**6); z=random.randint(-10**6,10**6)
    chk((y+z)**5-y**5==z*Q5(y,z),"factor")
    if y%2: chk(Q5(y,z)%2==1,"V2")
    if y%3: chk(Q5(y,z)%3!=0,"V3' (Q5 unit mod 3)")
    if y%5:
        D=z*Q5(y,z)
        for e in range(1,6): chk((D%5**e==0)==(z%5==0 and z%5**(e-1)==0),("V5 gain",y,z,e))
    if z%5==0: chk(Q5(y,z)%5==0,"5|z => 5|Q5")
for name,X in (("F",F),("L",L)):
    for k in range(1,K+1):
        Z=[X[n+k]-X[n] for n in range(4)]; W0=sum(X[i]**5 for i in range(k)); g=gcd(Z[0],Z[1])
        chk(22*W0==Psi(X[k],X[k+1])-Psi(X[0],X[1]),("identity",name,k))
        chk((g%2==0)==(k%3==0),("2|g iff 3|k",name,k))
        chk((g%5==0)==((k%20==0) if name=="F" else (k%4==0)),("5|g",name,k))
        chk((g%11==0)==(k%10==0),("11|g iff 10|k",name,k))
        if k%6==3: chk(Z[0]%4==2 and (Z[0]+Z[1])%4==0,("k=3 mod 6",name,k))
        for e in range(1,8):
            if g%2**e==0:   # Lemma 7 (2-adic) and Lemma 8
                chk((W0%2**e==0)==((Z[0]+Z[1])%2**(e+1)==0),("L7",name,k,e))
                if k%2==0: chk(Z[0]%2**(e+1)==0,("L8",name,k,e))
            if g%11**e==0:  # 11-adic lemma
                chk((W0%11**e==0)==(g%11**(e+1)==0),("L11",name,k,e))
print("p=5 lemma checks, k=1..%d:"%K,"all OK" if ok else "FAILURES")
