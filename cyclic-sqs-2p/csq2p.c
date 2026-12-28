/* Cyclic Steiner quadruple systems SQS(2p) for primes p = 3 (mod 4), by the patch construction.
   1) a perfect matching of the Koehler graph K_p minus the 7 vertices covered by the patch (Karp-Sipser, then Edmonds' blossom algorithm);
   2) all base blocks of the system;
   3) two independent checks:
      (A) every orbit of triples of Z_v (v = 2p) is covered exactly once (counting the one short orbit);
      (B) the blocks through 0 form a Steiner triple system on the other v - 1 points: every pair {x,y} of Z_v - {0} lies in exactly one of them.
   usage: csq2p p0 p1 step rest [folder [spoil]]   (the primes p = 3 mod 4 in [p0,p1] whose index mod step equals rest)
   folder: saves folder/sqs_{v}.txt when v <= 2000 ("-" = do not save).  spoil = 1: changes one point of one block (test: both checks must fail).
   output: p v base_blocks free_vertices checkA checkB seconds   (1 = passed, 0 = failed, -1 = not built) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef int32_t I;
static I m, N, V; static I *off; static uint16_t *A, *B; static I *mate, *lab, *par, *bas, *deg, *mk, *toc, *Q; static char *gone; static I st, nt, qh, qt;
static I mdc(I a, I b){ while(b){ I c=a%b; a=b; b=c; } return a; }
static inline I idc(I x, I y, I z){ I s; if(x>y){s=x;x=y;y=s;} if(y>z){s=y;y=z;z=s;} if(x>y){s=x;x=y;y=s;} return off[x]+y-x-1; }
static inline I terc(I v){ I a=A[v], b=B[v]; return a+b<=N?a+b:m-a-b; }
static inline void lados(I v, I k, I *x, I *y){ I a=A[v], b=B[v], c=terc(v); if(k==0){*x=a;*y=b;} else if(k==1){*x=a;*y=c;} else {*x=b;*y=c;} }
static inline I viz(I v, I k){                 /* neighbour across side k, or -1 */
    I a=A[v], b=B[v], c=terc(v), x, y, z; if(k==0){x=a;y=b;z=c;} else if(k==1){x=a;y=c;z=b;} else {x=b;y=c;z=a;}
    I s=x+y; if(s>N) s=m-s; I d=x>y?x-y:y-x, w=z==s?d:s; if(w==x||w==y||w==0) return -1; I u=idc(x,y,w); return gone[u]?-1:u; }
static I acha(I x){ while(bas[x]!=x) x=bas[x]=bas[bas[x]]; return x; }
static void poe(I x){ toc[nt++]=x; }
static I comum(I x, I y){ for(st++;;){ if(x>=0){ x=acha(x); if(mk[x]==st) return x; mk[x]=st; x=mate[x]<0?-1:par[mate[x]]; } I z=x; x=y; y=z; } }
static void encolhe(I x, I y, I top){ while(acha(x)!=top){ par[x]=y; y=mate[x]; if(lab[y]==2){ lab[y]=1; Q[qt++]=y; } if(bas[x]==x) bas[x]=top; if(bas[y]==y) bas[y]=top; x=par[y]; } }
static I aumenta(I r){
    nt=0; qh=qt=0; lab[r]=1; poe(r); Q[qt++]=r; I ok=0;
    while(qh<qt&&!ok){ I u=Q[qh++]; for(I k=0;k<3;k++){ I w=viz(u,k); if(w<0) continue;
        if(!lab[w]){ lab[w]=2; par[w]=u; poe(w); if(mate[w]<0){ while(w>=0){ I p=par[w], n=mate[p]; mate[w]=p; mate[p]=w; w=n; } ok=1; break; } lab[mate[w]]=1; poe(mate[w]); Q[qt++]=mate[w]; }
        else if(lab[w]==1&&acha(u)!=acha(w)){ I c=comum(u,w); encolhe(u,w,c); encolhe(w,u,c); } } }
    for(I i=0;i<nt;i++){ I x=toc[i]; lab[x]=0; bas[x]=x; par[x]=-1; } return ok; }
static I resolve(void){
    I i, k, livres=0; qh=qt=0; for(i=0;i<V;i++){ mate[i]=-1; lab[i]=0; bas[i]=i; par[i]=-1; }
    for(i=0;i<V;i++) if(!gone[i]){ deg[i]=0; for(k=0;k<3;k++) deg[i]+=viz(i,k)>=0; if(deg[i]==1) Q[qt++]=i; }
    I pos=0; for(;;){ I v; if(qh<qt) v=Q[qh++]; else { while(pos<V&&(gone[pos]||mate[pos]>=0)) pos++; if(pos>=V) break; v=pos++; qh=qt=0; }
        if(gone[v]||mate[v]>=0) continue; I best=-1, bd=9; for(k=0;k<3;k++){ I w=viz(v,k); if(w>=0&&mate[w]<0&&deg[w]<bd){ best=w; bd=deg[w]; } }
        if(best<0) continue; mate[v]=best; mate[best]=v;
        for(int z=0;z<2;z++){ I x=z?best:v; for(k=0;k<3;k++){ I w=viz(x,k); if(w>=0&&mate[w]<0&&--deg[w]==1&&qt<V) Q[qt++]=w; } } }
    for(i=0;i<V;i++) if(!gone[i]&&mate[i]<0&&!aumenta(i)) livres++;
    return livres; }
static I ehprimo(I n){ if(n<2) return 0; for(I d=2;(int64_t)d*d<=n;d++) if(n%d==0) return 0; return 1; }
static inline I L(I e, I i){ i%=m; if(i<0) i+=m; return (i%2==e)? i : i+m; }   /* point of Z_2m with residue i mod m and parity e */
static I *blk; static int64_t nb, cap;
static void poeb(I a, I b, I c, I d){ if(nb+1>cap){ cap=cap?2*cap:4096; blk=realloc(blk,sizeof(I)*4*cap); } I *q=blk+4*nb++; q[0]=a; q[1]=b; q[2]=c; q[3]=d; }
static const I REMQ[4][4]={{-6,1,6,-1},{-4,1,4,-1},{-2,-1,5,4},{0,4,5,1}};
static const I REMT[20][3]={{-6,-5,4},{-6,-4,3},{-6,-3,2},{-6,-2,5},{-6,0,6},{-5,-3,-2},{-5,-1,3},{-5,0,5},{-5,2,6},{-4,-3,0},{-4,-2,4},{-4,5,6},{-3,-1,1},{-3,3,5},{-3,4,6},{-2,1,2},{-2,3,6},{-1,2,5},{0,1,3},{2,3,4}};
static int monta(void){
    nb=0; const I K=6, h=(m-1)/2;
    for(I u=0;u<V;u++){ if(gone[u]||mate[u]<u) continue; I w=mate[u], k, x, y; for(k=0;k<3;k++) if(viz(u,k)==w) break; if(k==3) return 0;
        lados(u,k,&x,&y); poeb(L(0,0),L(0,x),L(0,y),L(0,x+y)); }                       /* parallelogram {0,x,y,x+y} in layer 0 */
    for(I b=K+1;b<=h;b++) poeb(L(0,0),L(1,0),L(1,b),L(1,-b));                            /* kites F_b */
    for(I i=1;i<=h;i++) for(I j=(i>K?i:K)+1;j<=h;j++) poeb(L(0,0),L(0,i+j),L(1,i),L(1,j));   /* symmetric 2+2 blocks */
    poeb(L(0,0),L(1,0),L(0,2),L(1,2));                                                    /* short orbit H_2 */
    for(int q=0;q<4;q++) poeb(L(0,0),L(0,REMQ[q][1]-REMQ[q][2]),L(1,REMQ[q][0]),L(1,REMQ[q][1]));
    for(int q=0;q<20;q++) poeb(L(0,0),L(1,REMT[q][0]),L(1,REMT[q][1]),L(1,REMT[q][2]));
    return 1; }
static void ord(I *s, int n){ for(int i=1;i<n;i++) for(int j=i;j>0&&s[j-1]>s[j];j--){ I t=s[j]; s[j]=s[j-1]; s[j-1]=t; } }
static int meia(const I *s, I v){ I t[4]; for(int i=0;i<4;i++) t[i]=(s[i]+m)%v; ord(t,4); return !memcmp(s,t,sizeof(t)); }
static int confA(void){                         /* orbits of triples */
    I v=2*m; int64_t G=v/3+1, tam=G*(int64_t)v; uint8_t *cnt=calloc(tam,1); if(!cnt) return -2; int ok=1;
    for(int64_t q=0;q<nb&&ok;q++){ I s[4]; memcpy(s,blk+4*q,sizeof(s)); for(int i=0;i<4;i++) if(s[i]<0||s[i]>=v) ok=0; if(!ok) break; ord(s,4);
        if(s[0]==s[1]||s[1]==s[2]||s[2]==s[3]){ ok=0; break; } int w=meia(s,v)?1:2;
        for(int o=0;o<4;o++){ I x[3], n=0; for(int i=0;i<4;i++) if(i!=o) x[n++]=s[i];
            I g1=x[1]-x[0], g2=x[2]-x[1], g3=v-x[2]+x[0], f=g1, sx=g2;
            if(g2<f||(g2==f&&g3<sx)){ f=g2; sx=g3; } if(g3<f||(g3==f&&g1<sx)){ f=g3; sx=g1; }
            int64_t id=(int64_t)f*v+sx; if(cnt[id]+w>2){ ok=0; break; } cnt[id]+=w; } }
    if(ok){ int64_t z=0; for(int64_t i=0;i<tam;i++){ if(cnt[i]==2) z++; else if(cnt[i]){ ok=0; break; } } if(z!=(int64_t)(v-1)*(v-2)/6) ok=0; }
    free(cnt); return ok; }
static int confB(void){                         /* derived system at the point 0 */
    I v=2*m; int64_t T=(int64_t)v*(v-1)/2, tot=0; uint8_t *pc=calloc(T,1); if(!pc) return -2; int ok=1;
#define IX(x,y) ((int64_t)(x)*(2*(int64_t)v-(x)-1)/2+((y)-(x)-1))
    for(int64_t q=0;q<nb&&ok;q++){ I s[4]; memcpy(s,blk+4*q,sizeof(s)); for(int i=0;i<4;i++) if(s[i]<0||s[i]>=v) ok=0; if(!ok) break; ord(s,4); int h=meia(s,v);
        for(int i=0;i<4&&ok;i++){ if(h){ int dup=0; for(int j=0;j<i;j++) if((s[i]-s[j]+v)%v==m) dup=1; if(dup) continue; }
            I x[3], n=0; for(int j=0;j<4;j++) if(j!=i) x[n++]=(s[j]-s[i]+v)%v; ord(x,3); if(x[0]==0){ ok=0; break; }
            int64_t e1=IX(x[0],x[1]), e2=IX(x[0],x[2]), e3=IX(x[1],x[2]); if(pc[e1]||pc[e2]||pc[e3]){ ok=0; break; } pc[e1]=pc[e2]=pc[e3]=1; tot+=3; } }
    if(ok&&tot!=(int64_t)(v-1)*(v-2)/2) ok=0;
    free(pc); return ok; }
static void grava(const char *pasta){
    I v=2*m; char nome[600]; snprintf(nome,sizeof(nome),"%s/sqs_%d.txt",pasta,v); FILE *f=fopen(nome,"w"); if(!f) return;
    fprintf(f,"# cyclic SQS(%d): %lld base blocks; the system is all translates of these blocks modulo %d (each block once)\n",v,(long long)nb,v);
    for(int64_t q=0;q<nb;q++){ I s[4]; memcpy(s,blk+4*q,sizeof(s)); ord(s,4); fprintf(f,"%d %d %d %d\n",s[0],s[1],s[2],s[3]); } fclose(f); }
int main(int c, char **v){
    if(c<5){ fprintf(stderr,"usage: csq2p p0 p1 step rest [folder [spoil]]\n"); return 1; }
    I m0=atoi(v[1]), m1=atoi(v[2]), passo=atoi(v[3]), resto=atoi(v[4]), idx=0; const char *pasta=c>5&&strcmp(v[5],"-")?v[5]:NULL; int estraga=c>6?atoi(v[6]):0;
    static const I S[7][2]={{1,2},{1,3},{1,9},{2,6},{2,7},{3,5},{4,7}};
    for(m=m0;m<=m1;m++){ if(m%4!=3||m%3==0||!ehprimo(m)) continue; if(idx++%passo!=resto) continue; clock_t t0=clock();
        N=(m-1)/2; off=malloc(sizeof(I)*(N+2)); V=0; for(I a=1;a<=N;a++){ off[a]=V; I n=(m-a-1)/2-a; if(n>0) V+=n; }
        A=malloc(2*(size_t)V+2); B=malloc(2*(size_t)V+2); gone=calloc(V+1,1); I **arr[]={&mate,&lab,&par,&bas,&deg,&mk,&toc,&Q}; for(int i=0;i<8;i++) *arr[i]=calloc(V+8,sizeof(I));
        for(I a=1;a<=N;a++) for(I b=a+1;b<=(m-a-1)/2;b++){ I i=off[a]+b-a-1; A[i]=a; B[i]=b; gone[i]=mdc(mdc(a,b),m)>1; }
        I n7=0; for(int i=0;i<7;i++){ I a=S[i][0], b=S[i][1], s=a+b; if(s>N) s=m-s; I x=idc(a,b,s); if(!gone[x]){ gone[x]=1; n7++; } }
        I f1=n7==7?resolve():-1; int okA=-1, okB=-1; nb=0;
        if(f1==0&&monta()){ if(estraga&&nb>5) blk[4*5+3]=(blk[4*5+3]+1)%(2*m); okA=confA(); okB=confB(); if(pasta&&2*m<=2000&&okA==1&&okB==1) grava(pasta); }
        printf("%d %d %lld %d %d %d %.2f\n", m, 2*m, (long long)nb, f1, okA, okB, (double)(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout);
        for(int i=0;i<8;i++) free(*arr[i]); free(A); free(B); free(gone); free(off); }
    return 0; }
