# Numerical checks of the lemmas in PROOF4.md.
import sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 600
F=[0,1];L=[2,1]
for i in range(K+60): F.append(F[-1]+F[-2]); L.append(L[-1]+L[-2])
def v(p,x):
    c=0
    while x%p==0: x//=p; c+=1
    return c
ok=True
def chk(c,m):
    global ok
    if not c: ok=False; print("FAIL",m)
SF=[0];SL=[0]
for i in range(K+2): SF.append(SF[-1]+F[i]**4); SL.append(SL[-1]+L[i]**4)
for k in range(1,K+1):
    a,b,e=F[k-1],F[k],(-1)**k
    chk(a*a+a*b-b*b==e,("Cassini",k))
    BF=(2*a+b)*((2*b-a)**2+2*e)+4*e*(2*b-a); BL=(2*a+b)*((2*b-a)**2+2*e)-4*e*(2*b-a)
    chk(25*SF[k]==6*k+b*BF,("first window F",k)); chk(SL[k]==6*k+b*BL,("first window L",k))
    for X in (F,L):
        for n in range(4):
            chk((X[n+k]**4-X[n]**4)%b==0,("b | D_n",k,n))
    jj=v(5,k)
    for j in range(jj+1): chk(F[k]%5**j==0,("L5a",k,j))
    for j in range(1,jj+1): chk((25*SF[k]-20*k)%5**(j+2)==0,("Claim C",k,j))
    if k%3==0:
        for j in range(v(2,k)): chk(F[k]%2**(j+3)==0,("A2",k,j))
    chk((SL[k]-k)%5==0,("W_L(0) = k mod 5",k))
print("PROOF4 lemma checks, k = 1..%d:"%K,"all OK" if ok else "FAILURES")
