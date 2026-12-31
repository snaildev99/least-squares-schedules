// own brute-force test of every lemma. Facts are evaluated from their MEANING, nothing is taken from check5.
// build: -DM=3..6   run: lem SEED SECONDS MAXN
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 I;
#ifndef M
#define M 4
#endif
static const ll RN[6]={0,1,1,13,10,9}, RD[6]={1,1,1,12,9,8};
static const vector<array<ll,4>> VT[7]={{},{},{},{{4,3,1,0},{6,3,0,1}},{{3,2,1,0},{12,4,0,2},{1101,1000,633,-133}},
 {{8,5,3,0},{20,5,0,3},{76,50,31,-1},{49,50,49,-10},{31,50,76,-19}},{{35,18,11,1},{30,6,0,4},{13094,10000,9268,-1029},{9261,10000,13103,-2307},{6125,10000,19375,-3875}}};
mt19937_64 rg; ll rnd(ll a,ll b){return a+(ll)(rg()%(unsigned long long)(b-a+1));}
ll byq; vector<ll> p; int n; ll l[M]; int a[20]; ll bestq,bestc; vector<vector<int>> xs,ys; int phase;
void go(int i,int used){ // every set partition into at most M parts, no pruning
  if(i==n){ ll q=0,m=0; for(int j=0;j<M;j++){q+=l[j]*l[j];m=max(m,l[j]);}
    if(phase==0){bestq=min(bestq,q);bestc=min(bestc,m);} else if(phase==1){ if(q==bestq){xs.emplace_back(a,a+n);} if(m<=bestc) { if(q<byq){byq=q;ys.clear();} if(q==byq) ys.emplace_back(a,a+n);} } return; }
  for(int j=0;j<min(M,used+1);j++){ l[j]+=p[i]; a[i]=j; go(i+1,max(used,j+1)); l[j]-=p[i]; } }

map<string,array<ll,2>> cnt; // tests, failures
void ck(const char*k,bool ok){ auto&c=cnt[k]; c[0]++; if(!ok){ if(c[1]++<2){ printf("FAIL %s jobs",k); for(ll v:p)printf(" %lld",v); puts(""); } } }
int main(int argc,char**argv){ rg.seed(atoll(argv[1])); double secs=atof(argv[2]); int maxn=atoi(argv[3]); auto t0=chrono::steady_clock::now(); ll inst=0,over=0; double mxr=0; ll mx=0,mc=1;
 const vector<vector<ll>> EX={{},{},{},{9,6,6,4,4,4},{7,5,5,4,4,3,3,3},{19,14,14,12,12,10,10,8,8,8},{12,9,9,8,8,7,7,6,6,5,5,5}};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ inst++;
  int mode=rnd(0,9); if(inst==1) p=EX[M]; else if(mode<6){ p=EX[M]; for(auto&v:p) if(rnd(0,3)==0) v=max(0LL,v+rnd(-1,1)); if(rnd(0,3)==0) p.push_back(rnd(0,3)); } else if(mode==6){ p.assign(rnd(1,M+1),0); for(auto&v:p) v=rnd(0,6);} else { p.assign(rnd(M,maxn),0); int hi=rnd(2,25); for(auto&v:p) v=rnd(0,hi);} 
  sort(p.rbegin(),p.rend()); if((int)p.size()>maxn&&inst>1) p.resize(maxn); n=p.size(); if(accumulate(p.begin(),p.end(),0LL)==0) continue;
  phase=0; bestq=bestc=LLONG_MAX; go(0,0); phase=1; xs.clear(); ys.clear(); byq=LLONG_MAX; go(0,0);
  ll C=bestc; auto peak=[&](const vector<int>&x){ll q[M]={},m=0;for(int i=0;i<n;i++)q[x[i]]+=p[i];for(ll v:q)m=max(m,v);return m;};
  sort(xs.begin(),xs.end(),[&](auto&u,auto&v){return peak(u)>peak(v);}); ll X0=peak(xs[0]); if(X0*mc>mx*C){mx=X0;mc=C;} if(X0<=C&&rnd(0,9)) continue; if(X0>C) over++;
  for(int rep=0;rep<4;rep++){ const auto&x=rep<3?xs[rnd(0,min<ll>(3,xs.size()-1))]:xs[rnd(0,xs.size()-1)]; const auto&y=ys[rnd(0,ys.size()-1)]; ll X=peak(x);
   // random machine names, so all ties are broken at random; then a random least row / peak column
   int pr[M],pc[M]; iota(pr,pr+M,0); iota(pc,pc+M,0); shuffle(pr,pr+M,rg); shuffle(pc,pc+M,rg); vector<array<ll,M>> W(M); for(auto&r:W) r.fill(0); for(int i=0;i<n;i++) W[pr[y[i]]][pc[x[i]]]+=p[i];
   auto Rs=[&](int i){ll s=0;for(int j=0;j<M;j++)s+=W[i][j];return s;}; auto Ls=[&](int j){ll s=0;for(int i=0;i<M;i++)s+=W[i][j];return s;};
   int r0=0,c0=0; for(int i=0;i<M;i++){ if(Rs(i)<Rs(r0)) r0=i; if(Ls(i)>Ls(c0)) c0=i; } swap(W[0],W[r0]); for(auto&r:W) swap(r[0],r[c0]);
   auto sortrows=[&](vector<int> id,int key){ vector<array<ll,M>> v; for(int i:id) v.push_back(W[i]); stable_sort(v.begin(),v.end(),[&](auto&A,auto&B){return A[key]>B[key];}); for(size_t q=0;q<id.size();q++) W[id[q]]=v[q]; };
   auto sortcols=[&](vector<int> id,int key){ vector<array<ll,M>> v; for(int j:id){ array<ll,M> c; for(int i=0;i<M;i++) c[i]=W[i][j]; v.push_back(c);} stable_sort(v.begin(),v.end(),[&](auto&A,auto&B){return A[key]>B[key];}); for(size_t q=0;q<id.size();q++) for(int i=0;i<M;i++) W[i][id[q]]=v[q][i]; };
   { vector<int> all; for(int i=1;i<M;i++) all.push_back(i); sortrows(all,0); sortcols(all,1); }
   for(int k=1;k<M;k++){ vector<int> z; for(int i=k+1;i<M;i++){bool o=true;for(int h=0;h<k;h++) o&=W[i][h]==0; if(o) z.push_back(i);} sortrows(z,k); if(k+1<M){ z.clear(); for(int j=k+1;j<M;j++){bool o=true;for(int h=1;h<=k;h++) o&=W[h][j]==0; if(o) z.push_back(j);} sortcols(z,k+1);} }
   ll R[M],L[M]; for(int i=0;i<M;i++){R[i]=Rs(i);L[i]=Ls(i);} 
   for(int i=0;i<M;i++) ck("U",R[i]<=C); for(int i=1;i<M;i++){ ck("S2",R[i]>=R[0]); ck("S3",L[0]>=L[i]); } ck("X=L0",L[0]==X);
   for(int i=1;i<=M-2;i++){ ck("S4",W[i][0]>=W[i+1][0]); ck("S5",W[1][i]>=W[1][i+1]); }
   for(int k=1;k<M;k++) for(int i=k+1;i<=M-2;i++){ bool o=true; for(int h=0;h<k;h++) o&=!W[i][h]&&!W[i+1][h]; if(o) ck("T0",W[i][k]>=W[i+1][k]); }
   for(int k=2;k<M;k++) for(int j=k;j<=M-2;j++){ bool o=true; for(int h=1;h<k;h++) o&=!W[h][j]&&!W[h][j+1]; if(o) ck("T1",W[k][j]>=W[k][j+1]); }
   if(X>C) for(int i=0;i<M;i++) for(int j=1;j<M;j++) ck("K",W[i][0]<=L[j]);
   { ll s=0; for(ll v:R) s+=v; for(auto&t:VT[M]) ck("V",(I)t[0]*C-(I)t[1]*X-(I)t[2]*R[0]-(I)t[3]*s>=0); }
   for(int i=0;i<M;i++) for(int j=0;j<M;j++) if(W[i][j]>0) for(int q=0;q<M;q++){ if(q!=j) ck("Wx",W[i][j]>=L[j]-L[q]); if(q!=i) ck("Wy",W[i][j]>=R[i]-R[q]); }
   for(int u=0;u<M;u++) for(int v=0;v<M;v++) if(u!=v) for(int s=0;s<1<<M;s++) for(int t=0;t<1<<M;t++){ ll d=0,e=0; for(int b=0;b<M;b++){ if(s>>b&1){d+=W[b][u];e+=W[u][b];} if(t>>b&1){d-=W[b][v];e-=W[v][b];} } if(!(d<=0||d>=L[u]-L[v])) ck("C",false); if(!(e<=0||e>=R[u]-R[v])) ck("R",false); }
   cnt["C"][0]+=(ll)M*(M-1)<<(2*M); cnt["R"][0]+=(ll)M*(M-1)<<(2*M);
   for(int J=1;J<(1<<M);J+=2){ int nn=__builtin_popcount(J); if(nn==M) continue; for(int s=0;s<1<<M;s++) if(__builtin_popcount(s)==M-nn+1){ ll z=0,mu=0; for(int i=0;i<M;i++){ ll q=0; for(int j=0;j<M;j++) if(J>>j&1) q+=W[i][j]; if(s>>i&1) z+=q; else mu=max(mu,q);} ck("D core",RN[nn]*max(z,mu)>=RD[nn]*X); if(RD[nn]*X>RN[nn]*C){ char b[20]; sprintf(b,"D n=%d",nn); ck(b,RN[nn]*z>=RD[nn]*X); } } }
   for(int it=0;it<150;it++){ int J=rnd(1,(1<<M)-1); if(rnd(0,1)) J|=1; int nn=__builtin_popcount(J); ll Z[M]={}; bool rows=nn==M&&rnd(0,3)==0; int cons=rnd(0,2); vector<int> jl; for(int j=0;j<M;j++) if(J>>j&1) jl.push_back(j);
     for(int i=0;i<M;i++) for(int q=0;q<nn;q++) Z[rows?i:(cons==0&&rnd(0,2)?q:cons==1&&i<nn?i:rnd(0,nn-1))]+=W[i][jl[q]];
     ll sl=0,sz=0,m=0; for(int j:jl) sl+=L[j]*L[j]; for(int q=0;q<nn;q++){sz+=Z[q]*Z[q];m=max(m,Z[q]);} ck("E core",sl<=sz);
     ll lhs=0,rhs=0; for(int j:jl){ ll t=L[j]+rnd(-9,9); lhs+=2*t*L[j]-t*t; } for(int q=0;q<nn;q++){ ll lo=max(0LL,Z[q]-rnd(0,9)),hi=Z[q]+rnd(0,9); rhs+=(lo+hi)*Z[q]-lo*hi; } ck("E",lhs<=rhs);
     if(J&1){ if(nn==M) ck("P n=M",m>=C); else ck("P n<M",RN[nn]*m>=RD[nn]*X); } }
   ck("thm",M==3?12*X<=13*C:M==4?9*X<=10*C:M==5?8*X<=9*C:15*X<=17*C);
  } }
 printf("M=%d inst %lld with X>C %lld max ratio %lld/%lld |",M,inst,over,mx,mc); for(auto&[k,v]:cnt) printf(" %s:%lld/%lld",k.c_str(),v[1],v[0]); puts(""); }
