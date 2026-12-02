/* Theorem G checks (PROOF_ODD.md section 9).  One case per input block:
     mode p q E a v mu conjoff y0 y1 pi KMAX
     then p+1 coefficients of Psi_p reduced mod q^E (co_j for x^(p-j) y^j).
   mode 0 ("finite"): enumerate k = pi*t, t = 1..q^(E-1), i.e. every residue of k mod pi(q^E) with
     q | g; for 1 <= f <= mu compare min(f+a, V-v) (V = v_q(Psi(G_k,G_{k+1}) - Psi(Y)) mod q^E,
     V >= E gives f+a) with the conjecture f + conjoff.
   mode 1 ("brute"): k = 1..KMAX; actual v_q of the gcd of windows n < 200 (mod q^E) versus the
     Theorem G prediction (f = 0: 0; f > mu: min(f+a, f+mu-v); else as in mode 0). */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 M, q; static int E;
static u64 mulm(u64 a, u64 b){ return (u64)((u128)a*b % M); }
static u64 addm(u64 a, u64 b){ u64 s=a+b; return s>=M? s-M : s; }
static u64 subm(u64 a, u64 b){ return a>=b? a-b : a+M-b; }
static int vq(u64 x){ if(x==0) return E; int r=0; while(x%q==0){x/=q;r++;} return r; }
static int p; static u64 co[200], px[200], py[200];
static u64 psi(u64 x, u64 y){
  px[0]=1%M; py[0]=1%M;
  for(int i=1;i<=p;i++){ px[i]=mulm(px[i-1],x); py[i]=mulm(py[i-1],y); }
  u64 s=0; for(int j=0;j<=p;j++) s=addm(s, mulm(co[j], mulm(px[p-j],py[j])));
  return s;
}
static u64 powm(u64 b, int e){ u64 r=1%M; while(e){ if(e&1) r=mulm(r,b); b=mulm(b,b); e>>=1;} return r; }
int main(){
  int mode, a, v, mu, conjoff; u64 qq, y0, y1; long pi, KMAX;
  static u64 G[60000], S[60000];
  while(scanf("%d %d %llu %d %d %d %d %d %llu %llu %ld %ld",&mode,&p,&qq,&E,&a,&v,&mu,&conjoff,&y0,&y1,&pi,&KMAX)==12){
    q=qq; M=1; for(int i=0;i<E;i++) M*=q;
    for(int j=0;j<=p;j++) scanf("%llu",&co[j]);
    u64 base = psi(y0%M, y1%M);
    long checked=0, bad=0, tests=0, nf=0, nsmall=0;
    if(mode==0){
      /* A = [[0,1],[1,1]]^pi mod M acting on (G_n, G_{n+1}) */
      u64 a11=1,a12=0,a21=0,a22=1, b11=0,b12=1,b21=1,b22=1; long e=pi;
      while(e){ if(e&1){ u64 c11=addm(mulm(a11,b11),mulm(a12,b21)), c12=addm(mulm(a11,b12),mulm(a12,b22)),
                           c21=addm(mulm(a21,b11),mulm(a22,b21)), c22=addm(mulm(a21,b12),mulm(a22,b22));
                           a11=c11;a12=c12;a21=c21;a22=c22; }
                u64 c11=addm(mulm(b11,b11),mulm(b12,b21)), c12=addm(mulm(b11,b12),mulm(b12,b22)),
                    c21=addm(mulm(b21,b11),mulm(b22,b21)), c22=addm(mulm(b21,b12),mulm(b22,b22));
                b11=c11;b12=c12;b21=c21;b22=c22; e>>=1; }
      u64 x=y0%M, y=y1%M; long T=1; for(int i=0;i<E-1;i++) T*=q;
      for(long t=1;t<=T;t++){
        u64 nx=addm(mulm(a11,x),mulm(a12,y)), ny=addm(mulm(a21,x),mulm(a22,y)); x=nx; y=ny;
        int f0=vq(subm(x,y0%M)), f1=vq(subm(y,y1%M)); int f=f0<f1?f0:f1;
        if(f<1 || f>mu) continue;
        int V=vq(subm(psi(x,y),base));
        int val = (V>=E)? f+a : ((f+a)<(V-v)? f+a : V-v);
        checked++; if(val!=f+conjoff){ bad++; if(bad<=5) printf("  MISMATCH t=%ld f=%d V=%d val=%d conj=%d\n",t,f,V,val,f+conjoff); }
      }
      printf("finite p=%d q=%llu Y=(%llu,%llu) E=%d: t=1..%ld, residues with 1<=f<=mu: %ld, mismatches %ld\n",p,(unsigned long long)q,y0,y1,E,T,checked,bad);
    } else {
      long N=KMAX+202; G[0]=y0%M; G[1]=y1%M;
      for(long i=2;i<N;i++) G[i]=addm(G[i-1],G[i-2]);
      S[0]=0; for(long i=0;i<N-1;i++) S[i+1]=addm(S[i], powm(G[i],p));
      for(long k=1;k<=KMAX;k++){
        int f0=vq(subm(G[k],G[0])), f1=vq(subm(G[k+1],G[1])); int f=f0<f1?f0:f1;
        int pred;
        if(f==0) pred=0;
        else if(f>mu) pred = (f+a)<(f+mu-v)? f+a : f+mu-v;
        else { int V=vq(subm(psi(G[k],G[k+1]),base)); pred = (V>=E)? f+a : ((f+a)<(V-v)? f+a : V-v); }
        if(f+a>=E-1 || pred>=E-1) continue;   /* too close to the precision */
        int act=E; for(long n=0;n<200 && act>0;n++){ int t=vq(subm(S[n+k],S[n])); if(t<act) act=t; }
        tests++; if(f>=1) nf++; if(f>=1 && f<=mu) nsmall++;
        if(getenv("SABOTAGE") && f>=1 && f>mu) pred+=1;
        if(getenv("SABOTAGE2") && f>=1 && f<=mu) pred+=1;
        if(act!=pred){ bad++; if(bad<=5) printf("  MISMATCH k=%ld f=%d actual=%d predicted=%d\n",k,f,act,pred); }
      }
      printf("brute p=%d q=%llu Y=(%llu,%llu) E=%d: k=1..%ld, %ld tests (q|g: %ld, of which 1<=f<=mu: %ld), mismatches %ld\n",p,(unsigned long long)q,y0,y1,E,KMAX,tests,nf,nsmall,bad);
    }
    fflush(stdout);
  }
  return 0;
}
