// SPDX-License-Identifier: GPL-3.0-or-later
// Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl). New file.
// Offline certificate generator for the moduli 3 <= q < 2^17. UNTRUSTED: the Lean kernel checks
// its output (code/J2Cert/Check.lean, Sound.lean). The search is the one of ankeny-grh's checker
// (breadth-first search in Z/q from 1 with the first 3, then 8, then all primes g <= yOf q, g < q,
// gcd(g, q) = 1); the exponent words are read off the search tree.
// usage: gen LO HI [PRIMES_OUT] > cert.txt
//   cert lines: q r g1..gr t, then per prime step: p [a1..ar]
//   PRIMES_OUT lines: p g l1 e1 l2 e2 ... (primitive root g mod p, factorization of p - 1)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define N (1<<17)
static int spf[N], groot[N];
static int sp[400], nsp;
static uint64_t gcd(uint64_t a, uint64_t b){while(b){uint64_t t=a%b;a=b;b=t;}return a;}
static uint64_t pw(uint64_t b, uint64_t e, uint64_t m){uint64_t r=1%m;b%=m;while(e){if(e&1)r=r*b%m;b=b*b%m;e>>=1;}return r;}
static uint64_t yOf(uint64_t q){int k=63-__builtin_clzll(q);__int128 c=6931471803ULL;c=c*c*21*k*k;__int128 d;
  // exact 5*10^20
  d=(__int128)5; for(int i=0;i<20;i++) d*=10; return (uint64_t)(c/d);}
int main(int argc,char**argv){
  int LO=atoi(argv[1]), HI=atoi(argv[2]);
  for(int i=2;i<N;i++) if(!spf[i]) for(int j=i;j<N;j+=i) if(!spf[j]) spf[j]=i;
  for(int g=2;g<2000;g++){int ok=1;for(int d=2;d<g;d++) if(g%d==0){ok=0;break;} if(ok) sp[nsp++]=g;}
  for(int p=2;p<N;p++) if(spf[p]==p){ int fs[20],nf=0; int m=p-1; while(m>1){int l=spf[m]; fs[nf++]=l; while(m%l==0) m/=l;}
    for(int g=1;g<p;g++){int ok=1; for(int i=0;i<nf;i++) if(pw(g,(p-1)/fs[i],p)==1){ok=0;break;} if(ok){groot[p]=g;break;}} }
  int32_t *par=malloc(sizeof(int32_t)*N); uint8_t *pg=malloc(N); int32_t *queue=malloc(sizeof(int32_t)*N);
  for(int q=LO;q<HI;q++){
    if(q<=2) continue;
    uint64_t y=yOf(q); int gens[400], r=0, ok=0;
    int ks[3]={3,8,100000};
    for(int t=0;t<3 && !ok;t++){
      r=0; for(int i=0;i<nsp && r<ks[t];i++){int g=sp[i]; if(g<=y && g<q && gcd(g,q)==1) gens[r++]=g;}
      for(int i=0;i<q;i++) par[i]=-2;
      par[1]=-1; int h=0,tl=0; queue[tl++]=1;
      while(h<tl){int x=queue[h++]; for(int i=0;i<r;i++){int z=(int)((int64_t)x*gens[i]%q); if(par[z]==-2){par[z]=x;pg[z]=i;queue[tl++]=z;}}}
      ok=1; for(int a=0;a<q;a++) if(gcd(a,q)==1 && par[a]==-2){ok=0;break;}
    }
    if(!ok){fprintf(stderr,"FAIL q=%d\n",q); printf("%d FAIL\n",q); continue;}
    printf("%d %d",q,r); for(int i=0;i<r;i++) printf(" %d",gens[i]);
    int ps[20],np=0,m=q; while(m>1){int l=spf[m]; ps[np++]=l; m/=l;}
    printf(" %d",np);
    uint64_t d=1;
    for(int j=0;j<np;j++){int p=ps[j]; uint64_t D=d*p; uint64_t T; int need=1;
      if(d%p==0) T=(1+d)%D; else if(p==2) need=0; else { // CRT: T = 1 mod d, = g mod p
        uint64_t g=groot[p]; T=0; for(uint64_t k=0;k<p;k++){uint64_t c=1+d*k; if(c%p==g%p){T=c%D;break;}} }
      printf(" %d",p);
      if(need){ uint64_t x=T; while(gcd(x,q)!=1) x+=D; x%=q; // lift
        int cnt[400]; memset(cnt,0,sizeof(int)*r); int z=(int)x; while(par[z]!=-1){cnt[pg[z]]++; z=par[z];}
        for(int i=0;i<r;i++) printf(" %d",cnt[i]); }
      d=D; }
    printf("\n");
  }
  // the prime table, if a third argument is given
  if(argc>3){FILE*f=fopen(argv[3],"w"); for(int p=2;p<N;p++) if(spf[p]==p){fprintf(f,"%d %d",p,groot[p]); int m=p-1; while(m>1){int l=spf[m],e=0; while(m%l==0){m/=l;e++;} fprintf(f," %d %d",l,e);} fprintf(f,"\n");} fclose(f);}
  return 0;
}
