#!/usr/bin/env python3
"""Modular tests of the window gcd correction rule.

Uses augmented symmetric-power matrices and binary powering, so lengths
d*p**(b0+C) need not be enumerated. Every parameter set is recomputed at
two modulus caps. Selected small lengths are cross-checked by direct exact
integer gcds of 2*t+4 windows. No sampled assertions establish a theorem.
"""
from math import gcd, comb
from functools import reduce
from argparse import ArgumentParser
import json

def vp(n,p):
    if n==0:raise ValueError("zero valuation")
    e=0
    while n%p==0:e+=1;n//=p
    return e

def divisors(n):return [d for d in range(1,n+1) if n%d==0]

def semisimple_order(a,p):
    x,y=0,1;T=0
    while True:
        x,y=y,(a*y+x)%p;T+=1
        if (x,y)==(0,1):break
        assert T<=p*p*4
    while T%p==0:T//=p
    return T

def data(a,x,y,t,p):
    Q=y*y-a*x*y-x*x
    u=[0,1]
    while len(u)<=t:u.append(a*u[-1]+u[-2])
    C=vp(abs(Q),p)+vp(t,p)+sum((t+1-i)*vp(u[i],p) for i in range(1,t+1))
    b0=0
    while p**b0<t+1:b0+=1
    b0+=p==2
    return Q,C,b0,semisimple_order(a,p)

def mm(A,B,m):
    n=len(A);BT=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col))%m for col in BT] for row in A]

class Oracle:
    def __init__(self,a,x,y,t,p,cap,maxbits):
        self.p=p;self.cap=cap;self.mod=p**cap;self.t=t
        n=t+2;m=self.mod
        A=[[0]*n for _ in range(n)]
        for i in range(t+1):
            for j in range(i+1):A[i][t-j]=comb(i,j)*a**(i-j)%m
        A[-1][0]=1;A[-1][-1]=1
        self.powers=[A]
        for _ in range(maxbits-1):self.powers.append(mm(self.powers[-1],self.powers[-1],m))
        self.states=[]
        for _ in range(t+1):
            self.states.append([pow(x,t-i,m)*pow(y,i,m)%m for i in range(t+1)])
            x,y=y,(a*y+x)%m
        self.cache={}
    def value(self,k):
        if k in self.cache:return self.cache[k]
        n=self.t+2;m=self.mod;row=[0]*(n-1)+[1];j=0
        kk=k
        while kk:
            if kk&1:
                A=self.powers[j]
                row=[sum(row[i]*A[i][l] for i in range(n))%m for l in range(n)]
            kk//=2;j+=1
        g=reduce(gcd,(sum(z*w for z,w in zip(row,state))%m for state in self.states),m)
        assert g!=m,("valuation cap saturated",k,self.p,self.cap)
        out=vp(g,self.p);self.cache[k]=out
        return out

def direct(a,x,y,t,k,p):
    u=[x,y]
    while len(u)<k+2*t+4:u.append(a*u[-1]+u[-2])
    pref=[0]
    for z in u:pref.append(pref[-1]+z**t)
    vals=[pref[n+k]-pref[n] for n in range(2*t+4)]
    g=reduce(gcd,vals[:t+1])
    assert g==reduce(gcd,vals)
    return vp(g,p)

def audit(a,x,y,t,p,small=100,extra_b=5):
    Q,C,b0,Ap=data(a,x,y,t,p);M=p*p-1;ds=divisors(M)
    lengths=set(range(1,small+1))
    for d in ds:
        lengths.add(d*p**(b0+C))
        lengths.update(d*p**b for b in range(b0,b0+extra_b+1))
    lengths.update(gcd(k,M)*p**vp(k,p) for k in range(1,small+1))
    maxbits=max(lengths).bit_length()
    scale=gcd(x,y)
    cap=3*C+3*b0+t*(vp(scale,p) if scale%p==0 else 0)+20
    O=Oracle(a,x,y,t,p,cap,maxbits);P=Oracle(a,x,y,t,p,cap+2,maxbits)
    for k in sorted(lengths):
        assert O.value(k)==P.value(k)
    exact_count=0
    for k in (1,2,3,4,5,6,8,10,12,18,20,24):
        assert O.value(k)==direct(a,x,y,t,k,p),(a,x,y,t,p,k)
        exact_count+=1
    failures=[];checks=0
    for d in ds:
        base=O.value(d*p**b0);terminal=O.value(d*p**(b0+C))
        for b in range(b0,b0+extra_b+1):
            expect=base+b-b0 if d%Ap==0 else min(base+b-b0,terminal)
            actual=O.value(d*p**b);checks+=1
            if actual!=expect:
                failures.append(dict(kind="lift",a=a,x=x,y=y,t=t,p=p,Q=Q,C=C,b0=b0,Ap=Ap,
                                     d=d,b=b,base=base,terminal=terminal,expect=expect,actual=actual))
    for k in range(1,small+1):
        d=gcd(k,M);b=vp(k,p);reduced=d*p**b;checks+=1
        if O.value(k)!=O.value(reduced):
            failures.append(dict(kind="reduction",a=a,x=x,y=y,t=t,p=p,Q=Q,C=C,b0=b0,
                                 Ap=Ap,k=k,reduced=reduced,actual=O.value(k),expect=O.value(reduced)))
    return checks,exact_count,failures,max(lengths)

def main():
    ap=ArgumentParser();ap.add_argument("--full",action="store_true");args=ap.parse_args()
    seeds=[(1,1),(1,2),(1,3),(1,4),(1,5),(2,1),(2,3),(3,2),(2,4)]
    coeffs=[1,2,3,4] if args.full else [1,2,3]
    ts=[1,3,5,7,11] if args.full else [1,3,5,7]
    ps=[2,3,5,7,11] if args.full else [2,3,5,7]
    cases=checks=exact=0;fail=[];largest=0
    for a in coeffs:
        for x,y in seeds:
            for t in ts:
                for p in ps:
                    n,e,f,l=audit(a,x,y,t,p)
                    cases+=1;checks+=n;exact+=e;fail.extend(f);largest=max(largest,l)
    print(json.dumps(dict(parameter_sets=cases,checks=checks,direct_exact_checks=exact,
                          largest_length=largest,failures=fail[:100],failure_count=len(fail)),sort_keys=True))
    if fail: raise SystemExit(1)
if __name__=="__main__":main()

