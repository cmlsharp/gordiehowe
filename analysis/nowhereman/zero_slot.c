// Pr[s(r)=0] for s with iid uniform coeffs in {-eta..eta}, ring Z_q[X]/(X^n+1), r of order 2n.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef long double LD;
static uint64_t pw(uint64_t b,uint64_t e,uint64_t m){uint64_t r=1;b%=m;while(e){if(e&1)r=r*b%m;b=b*b%m;e>>=1;}return r;}
static LD phi(uint64_t x,uint64_t q,int eta){LD s=1;for(int e=1;e<=eta;e++)s+=2*cosl(2*3.141592653589793238462643383279502884L*(LD)((x*e)%q)/q);return s/(2*eta+1);}
static int order(uint64_t z,uint64_t q){uint64_t x=z;int k=1;while(x!=1){x=x*z%q;k++;if(k>1000000)return -1;}return k;}
static uint64_t findgen(uint64_t q){ // primitive root
  uint64_t m=q-1,f[64];int nf=0;for(uint64_t p=2;p*p<=m;p++)if(m%p==0){f[nf++]=p;while(m%p==0)m/=p;} if(m>1)f[nf++]=m;
  for(uint64_t g=2;;g++){int ok=1;for(int i=0;i<nf;i++)if(pw(g,(q-1)/f[i],q)==1){ok=0;break;} if(ok)return g;}}
// returns exact Fourier probability; fills max |prod| over a!=0 (log2), argmax coset rep
static LD fourier(uint64_t q,int n,uint64_t zeta,int eta,LD*maxlog2,uint64_t*arg,int verbose){
  uint64_t g=findgen(q); uint64_t ncos=(q-1)/(2*n);
  uint64_t *H=malloc(sizeof(uint64_t)*n); H[0]=1; for(int k=1;k<n;k++)H[k]=H[k-1]*zeta%q; // zeta^k, k<n
  uint64_t gstep=g, a0=1; LD tot=1, best=-1e300; uint64_t bi=0;
  // coset reps g^i, i<ncos: distinct cosets since g^i in H iff (q-1)/(2n) | i
  for(uint64_t i=0;i<ncos;i++){
    LD lg=0; int neg=0;
    for(int k=0;k<n;k++){LD v=phi(a0*H[k]%q,q,eta); if(v<0)neg^=1; lg+=logl(fabsl(v));}
    LD prod=expl(lg); tot+= (LD)(2*n)*(neg?-prod:prod);
    if(lg>best){best=lg;bi=a0;}
    a0=a0*gstep%q;
  }
  *maxlog2=best/logl(2); *arg=bi; free(H);
  return tot/q;
}
int main(int argc,char**argv){
  // ---- toy brute-force checks ----
  uint64_t toys[]={17,97,113,193,257,337,353,401,433,449};
  int n=8;
  for(int t=0;t<10;t++){uint64_t p=toys[t]; uint64_t g=findgen(p); uint64_t z=pw(g,(p-1)/16,p);
    if(order(z,p)!=16){printf("bad order\n");return 1;}
    for(int eta=2;eta<=4;eta+=2){
      uint64_t r=pw(z,3,p); // slot root z^3
      // exact enumeration
      int B=2*eta+1; uint64_t N=1; for(int i=0;i<n;i++)N*=B; uint64_t cnt=0;
      uint64_t rp[8]; rp[0]=1; for(int i=1;i<n;i++)rp[i]=rp[i-1]*r%p;
      int c[8]={0}; for(uint64_t it=0;it<N;it++){ long long v=0; for(int i=0;i<n;i++) v+=(long long)(c[i]-eta)*(long long)rp[i];
        v%= (long long)p; if(v==0)cnt++;
        for(int i=0;i<n;i++){if(++c[i]<B)break;c[i]=0;} }
      LD ml; uint64_t ar; LD f=fourier(p,n,z,eta,&ml,&ar,0);
      LD ex=(LD)cnt/N; LD bound=1.0L/p+powl(2,ml);
      printf("toy p=%3lu eta=%d exact=%.15Lf fourier=%.15Lf diff=%.2Le bound=%.6Lf %s\n",p,eta,ex,f,ex-f,bound,ex<=bound*(1+1e-12)?"ok":"VIOLATED");
    }}
  // ---- ML-DSA ----
  uint64_t q=8380417, zeta=1753;
  printf("order(1753)=%d, zeta^256=%lu (q-1=%lu), gen=%lu\n",order(zeta,q),pw(zeta,256,q),q-1,findgen(q));
  for(int eta=2;eta<=4;eta+=2){
    LD ml; uint64_t ar; LD f=fourier(q,256,zeta,eta,&ml,&ar,1);
    // count coset elements within q/50 of 0
    int near=0; uint64_t h=ar; for(int k=0;k<512;k++){uint64_t x=h; uint64_t d=x<q-x?x:q-x; if(d<q/50)near++; h=h*zeta%q;}
    LD M=powl(2,ml), P=1.0L/q+M;
    printf("eta=%d: log2 M=%.4Lf  coset rep a=%lu  near-zero(<q/50) elems=%d/512\n",eta,ml,ar,near);
    printf("   P bound=%.10Le log2=%.6Lf ; log2(1/q)=%.6Lf ; exact Fourier Pr=%.10Le log2=%.6Lf, (Pr-1/q)*q=%.3Le\n",
      P,log2l(P),-log2l((LD)q),f,log2l(f),(f-1.0L/q)*q);
    int ells[2]; int ne=0; if(eta==2){ells[0]=4;ells[1]=7;ne=2;} else {ells[0]=5;ne=1;}
    for(int i=0;i<ne;i++){int l=ells[i]; printf("   ell=%d: log2 Z=%.4Lf (naive %.4Lf)\n",l,8+l*log2l(P),8-l*log2l((LD)q));}
  }
  return 0;
}
