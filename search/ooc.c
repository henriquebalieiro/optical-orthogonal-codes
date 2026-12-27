// Local search for (n,4,2) optical orthogonal codes that reach the bound J(n,4,2).
// Build: gcc -O3 -o ooc ooc.c      Usage: ooc n seconds seed p g1 [g2 ...]
// g = generators of the group of multipliers (1 = no symmetry); p = chance, in 1/100000, of a move that loses codewords (50 to 1000).
// Example, about 10 seconds:  ooc 41 60 1 50 1        Example, n = 65:  ooc 65 300 1 200 16
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define NM 128
static int n,id[NM][NM],nt,*mapa;
static uint64_t s0,s1; static inline uint64_t rn(void){uint64_t a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
static int cmpi(const void*a,const void*b){return *(int*)a-*(int*)b;}
static int canon4(int*v,int*o){ // 4 points; returns the canonical key, or -1 for a short orbit
  int p[4];memcpy(p,v,16);qsort(p,4,4,cmpi);int d[4]={p[1]-p[0],p[2]-p[1],p[3]-p[2],n-p[3]+p[0]};long best=-1;int bi=0;
  for(int r=0;r<4;r++){long k=((long)d[r]*n+d[(r+1)&3])*n+d[(r+2)&3];if(best<0||k<best){best=k;bi=r;}else if(k==best)return -1;}
  o[0]=0;o[1]=d[bi];o[2]=o[1]+d[(bi+1)&3];o[3]=o[2]+d[(bi+2)&3];return (int)((o[1]*(long)n+o[2])*n+o[3]);}
static int trio(int a,int b,int c){int x=(b-a+n)%n,y=(c-a+n)%n;return id[x][y];}
int main(int ac,char**av){
  n=atoi(av[1]);double lim=atof(av[2]);uint64_t sem=strtoull(av[3],0,10);int pm=atoi(av[4]);
  s0=sem*0x9E3779B97F4A7C15ULL+1;s1=sem^0xD1B54A32D192ED03ULL;for(int i=0;i<20;i++)rn();
  int G[NM],ng=1,in[NM]={0};G[0]=1;in[1%n]=1;for(int i=0;i<ng;i++)for(int k=5;k<ac;k++){int x=G[i]*atoi(av[k])%n;if(!in[x]){in[x]=1;G[ng++]=x;}}
  int J=((n-1)*((n-2)/2)/3)/4; if(n%24==0)J--;
  static int kid[NM*NM];memset(kid,-1,sizeof kid);
  for(int a=1;a<n;a++)for(int b=a+1;b<n;b++){int d[3]={a,b-a,n-b};if(d[0]==d[1]&&d[1]==d[2]){id[a][b]=id[b][a]=-1;continue;}
    int k=1<<30;for(int r=0;r<3;r++){int q=d[r]*n+d[(r+1)%3];if(q<k)k=q;}if(kid[k]<0)kid[k]=nt++;id[a][b]=id[b][a]=kid[k];}
  int *ta=malloc(nt*4),*tb=malloc(nt*4),*tc=malloc(nt*4),*tw=calloc(nt,4),nc=0;for(int i=0;i<nt;i++)tc[i]=-1;
  for(int a=1;a<n;a++)for(int b=a+1;b<n;b++)if(id[a][b]>=0){ta[id[a][b]]=a;tb[id[a][b]]=b;}
  for(int t=0;t<nt;t++)if(tc[t]<0){for(int g=0;g<ng;g++){int u=id[ta[t]*G[g]%n][tb[t]*G[g]%n];if(tc[u]<0){tc[u]=nc;tw[nc]++;}}nc++;}
  mapa=malloc(sizeof(int)*n*n*n);memset(mapa,-1,sizeof(int)*n*n*n);
  int cap=1<<16,nq=0;int *w=malloc(cap*4),*ne=malloc(cap*4),**el=malloc(cap*sizeof*el),(*rep)[4]=malloc(cap*16);
  int *vis=calloc(nt,4),carimbo=0;
  for(int a=1;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){int v[4]={0,a,b,c},o[4],k=canon4(v,o);if(k<0||o[1]!=a||o[2]!=b||o[3]!=c||mapa[k]!=-1)continue;
    int L[4*NM],nl=0,ok=1,cnt=0;carimbo++;
    for(int g=0;g<ng;g++){int z[4]={0,a*G[g]%n,b*G[g]%n,c*G[g]%n},oo[4],kk=canon4(z,oo);if(mapa[kk]!=-1)continue;mapa[kk]=-2;cnt++;
      int T[4]={trio(oo[0],oo[1],oo[2]),trio(oo[0],oo[1],oo[3]),trio(oo[0],oo[2],oo[3]),trio(oo[1],oo[2],oo[3])};
      for(int i=0;i<4;i++){if(T[i]<0||vis[T[i]]==carimbo){ok=0;}else{vis[T[i]]=carimbo;L[nl++]=T[i];}}}
    if(!ok)continue;int E[4*NM],m=0;for(int i=0;i<nl;i++){int e=tc[L[i]],j;for(j=0;j<m&&E[j]!=e;j++);if(j==m)E[m++]=e;}
    if(nq==cap){cap*=2;w=realloc(w,cap*4);ne=realloc(ne,cap*4);el=realloc(el,cap*sizeof*el);rep=realloc(rep,cap*16);}
    w[nq]=cnt;ne[nq]=m;el[nq]=malloc(m*4);memcpy(el[nq],E,m*4);memcpy(rep[nq],v,16);nq++;}
  int *ni=calloc(nc,4),**inc=malloc(nc*sizeof*inc);for(int q=0;q<nq;q++)for(int i=0;i<ne[q];i++)ni[el[q][i]]++;
  int sobra=0,gg=0;for(int e=0;e<nc;e++){inc[e]=malloc(ni[e]*4+4);if(ni[e])sobra+=tw[e];ni[e]=0;}
  for(int q=0;q<nq;q++){int x=w[q],y=gg;while(y){int t=x%y;x=y;y=t;}gg=x;for(int i=0;i<ne[q];i++)inc[el[q][i]][ni[el[q][i]]++]=q;}
  printf("n=%d bound=%d multipliers=%d triples=%d (%d classes) quadruples=%d ",n,J,ng,nt,nc,nq);
  if(!nq||sobra/4<J||J%gg){printf("impossible with these multipliers (at most %d codewords, gcd %d)\n",sobra/4,gg);return 2;} printf("\n");
  if(lim<=0)return 0;
  int *own=malloc(nc*4),*unc=malloc(nc*4),*pos=malloc(nc*4),nu=0,*st=calloc(nq,4);long long *tab=calloc(nq,8),it=0;int carq=0;
  for(int e=0;e<nc;e++){own[e]=-1;if(ni[e]){pos[e]=nu;unc[nu++]=e;}}
  int tot=0,best=0;double t0=clock();int wm=0;for(int q=0;q<nq;q++)if(w[q]>wm)wm=w[q];
  for(;;it++){ if((it&0xFFFFF)==0&&(clock()-t0)/CLOCKS_PER_SEC>lim)break;
    if(!nu)break;int e=unc[rn()%nu],bq=-1,bc=1<<30,emp=0;
    for(int i=0;i<ni[e];i++){int q=inc[e][i],c=-w[q];carq++;for(int j=0;j<ne[q];j++){int o=own[el[q][j]];if(o>=0&&st[o]!=carq){st[o]=carq;c+=w[o];}}
      if(tab[q]>it&&tot-c<=best)continue; if(c<bc){bc=c;bq=q;emp=1;}else if(c==bc&&rn()%++emp==0)bq=q;}
    if(bq<0)continue; if(bc>0){int pr=pm;for(int k=wm;k<bc;k+=wm)pr=pr/20;if((int)(rn()%100000)>=pr)continue;}
    for(int j=0;j<ne[bq];j++){int o=own[el[bq][j]];if(o>=0){tot-=w[o];tab[o]=it+5+rn()%15;for(int k=0;k<ne[o];k++){int f=el[o][k];own[f]=-1;pos[f]=nu;unc[nu++]=f;}}}
    for(int j=0;j<ne[bq];j++){int f=el[bq][j];own[f]=bq;int p=pos[f];nu--;unc[p]=unc[nu];pos[unc[p]]=p;}
    tot+=w[bq]; if(tot>best){best=tot; if(best>=J)break;}
  }
  double seg=(clock()-t0)/CLOCKS_PER_SEC;printf("n=%d multipliers=%d seed=%llu best=%d of %d steps=%lld %.1f s\n",n,ng,(unsigned long long)sem,best,J,it,seg);
  if(best<J)return 1;
  char nome[200];sprintf(nome,"found_%d_%d_%llu.txt",n,ng,(unsigned long long)sem);FILE*f=fopen(nome,"w");int cont=0;
  fprintf(f,"# optimal (%d,4,2) optical orthogonal code, %d codewords; each line = the 4 pulse positions modulo %d\n",n,J,n);carq++;
  for(int e=0;e<nc;e++){int q=own[e];if(q<0||st[q]==carq)continue;st[q]=carq;int K[NM],nk=0;
    for(int g=0;g<ng;g++){int z[4],oo[4];for(int i=0;i<4;i++)z[i]=rep[q][i]*G[g]%n;int k=canon4(z,oo),j;for(j=0;j<nk&&K[j]!=k;j++);if(j<nk)continue;K[nk++]=k;fprintf(f,"%d %d %d %d\n",oo[0],oo[1],oo[2],oo[3]);cont++;}}
  fclose(f);printf("found n=%d with %d codewords: %s\n",n,cont,nome);return 0;}
