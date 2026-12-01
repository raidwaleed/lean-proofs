# Independent re-test of the odd-power conjecture stated in the README:
#   G^p_X(k) = G^1_X(k) * Gain / Loss   (p odd, X = F or L)
# Loss: primes q with alpha(q) = 2 mod 4, alpha(q) | k, (p mod (q-1)) >= alpha(q)/2;  q = 2: p >= 3 and 6 | k.
# Gain: primes q | p with alpha(q) != 2 mod 4: q^{v_q(p)} if pi_X(q) | k.
# G^p computed exactly from p+1 consecutive windows (order-(p+1) recurrence with constant term +-1); we use 2p+6.
import sys
from math import gcd
from functools import reduce
P_LIST=[int(x) for x in sys.argv[1].split(',')] if len(sys.argv)>1 else [3,5,7,9,11,13,15]
K=int(sys.argv[2]) if len(sys.argv)>2 else 600
EXTRA=[int(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 else []
N=max(K,max(EXTRA or [0]))+200
F=[0,1];L=[2,1]
for i in range(N): F.append(F[-1]+F[-2]); L.append(L[-1]+L[-2])
def primes_upto(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
def alpha(q):
    a,b,n=0,1,0
    while True:
        a,b=b,(a+b)%q; n+=1
        if a==0: return n
def period(seq0,seq1,q):
    a,b,n=seq0%q,seq1%q,0
    s0=(a,b)
    while True:
        a,b=b,(a+b)%q; n+=1
        if (a,b)==s0: return n
def G(X,k,p):
    W=2*p+6; pre=[0]
    for i in range(k+W+2): pre.append(pre[-1]+X[i]**p)
    return reduce(gcd,(pre[n+k]-pre[n] for n in range(W)))
def G1(X,k): return gcd(X[k+1]-X[1],X[k+2]-X[2])
def vq(q,x):
    c=0
    while x%q==0: x//=q; c+=1
    return c
def pfac(n):
    r=set();d=2
    while d*d<=n:
        while n%d==0: r.add(d); n//=d
        d+=1
    if n>1: r.add(n)
    return r
# candidates: 2, primes dividing p, and prime factors of Lucas numbers L_j (j odd <= max p): any loss prime q has
# alpha(q) = 2j with j odd, j <= p, hence q | F_{2j} / F_j = L_j.
cand={2}
for p in P_LIST: cand|=pfac(p)
for j in range(1,max(P_LIST)+1,2): cand|=pfac(L[j])
QS=sorted(cand)
AL={q:alpha(q) for q in QS}
def formula(name,X,k,p):
    g=G1(X,k); num=g; den=1
    for q in QS:
        a=AL[q]
        if q==2:
            if p>=3 and k%6==0: den*=2
            continue
        if a%4==2 and k%a==0 and (p%(q-1))>=a//2: den*=q
    for q in QS:
        if p%q==0 and AL[q]%4!=2:
            per=period(X[0],X[1],q)
            if k%per==0: num*=q**vq(q,p)
    if num%den: return None
    return num//den
bad=[]
ks=list(range(1,K+1))+EXTRA
for p in P_LIST:
    for name,X in (("F",F),("L",L)):
        for k in ks:
            f=formula(name,X,k,p); g=G(X,k,p)
            if f!=g: bad.append((p,name,k,g,f))
print("odd-p conjecture: p in",P_LIST,"k<=%d"%K,"extra",EXTRA,"->","0 mismatches" if not bad else "%d mismatches, first %s"%(len(bad),bad[:8]))
