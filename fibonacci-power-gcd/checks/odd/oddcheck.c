/* For each case (p, q, E, type, a) and each k = 1..KMAX, sequence F and L:
   v = v_q of the gcd of the windows W(n), n = 0..NW-1, computed mod M = q^E;
   f = v_q(g), g = gcd(Z0, Z1); compare v with the conjectured value. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
#define KMAX 5000
#define NW 200
static u64 M; static u64 q;
static u64 mulm(u64 a, u64 b){ return (u64)((u128)a*b % M); }
static u64 powm(u64 b, int e){ u64 r=1%M; while(e){ if(e&1) r=mulm(r,b); b=mulm(b,b); e>>=1;} return r; }
static int vq(u64 x, int E){ if(x==0) return E; int r=0; while(x%q==0){x/=q;r++;} return r; }
int main(){
  int p, E, type, a; u64 qq; long bad=0, tests=0, skip=0;
  static u64 G[KMAX+NW+5], S[KMAX+NW+6];
  while(scanf("%d %llu %d %d %d",&p,&qq,&E,&type,&a)==5){
    q=qq; M=1; for(int i=0;i<E;i++) M*=q;
    for(int seq=0; seq<2; seq++){
      G[0]= seq? 2%M : 0; G[1]=1%M;
      int N=KMAX+NW+3;
      for(int i=2;i<N;i++){ G[i]=G[i-1]+G[i-2]; if(G[i]>=M) G[i]-=M; }
      S[0]=0; for(int i=0;i<N;i++){ u64 t=S[i]+powm(G[i],p); if(t>=M) t-=M; S[i+1]=t; }
      for(int k=1;k<=KMAX;k++){
        u64 z0=(G[k]+M-G[0])%M, z1=(G[k+1]+M-G[1])%M;
        int f=vq(z0,E), f1=vq(z1,E); if(f1<f) f=f1;
        int pred=f;
        if(type==3){ if(k%6==0) pred=f-1; }
        else if(type==1){ if(f>=1) pred=f-1; }
        else if(type==2){ if(f>=1) pred=f+a; }
        if(pred>=E || f>=E){ skip++; continue; }
        int v=E;
        for(int n=0;n<NW && v>0;n++){ u64 w=(S[n+k]+M-S[n])%M; int t=vq(w,E); if(t<v) v=t; }
        tests++;
        if(v!=pred){ bad++; if(bad<=30) printf("MISMATCH p=%d q=%llu seq=%c k=%d f=%d actual=%d predicted=%d\n",p,(unsigned long long)q,seq?'L':'F',k,f,v,pred); }
      }
    }
  }
  printf("tests %ld, skipped (valuation too close to E) %ld, mismatches %ld\n",tests,skip,bad);
  return 0;
}
