// Branch and bound for the L2-vs-makespan ratio on M machines. Floating point: a SEARCH only, never evidence.
// Rows = machines of a cap-C schedule y with least squares; columns = machines of a global squared-load minimiser x.
// w[i][j] >= 0. Column 0 is the peak. Facts and their justification: see RESULT.md and the header of check5.py.
#include <bits/stdc++.h>
#include <atomic>
#include <thread>
#include <mutex>
#include <condition_variable>
using namespace std;
#ifndef MM
#define MM 5
#endif
constexpr int M=MM,N=M*M,W=(N+1+3)/4*4,F=1<<M; // column N of a row = constant
#ifndef GG
#define GG 65536
#endif
constexpr double G=GG;
typedef uint64_t u64;
static double rg(double x){return round(x*G)/G;}
static long long ig(double x){return llround(x*G);}
// ratios of fewer machines, R_1=1,R_2=1,R_3=13/12,R_4=10/9,R_5=9/8 (only used with n<M)
const int RN[7]={0,1,1,13,10,9,17},RD[7]={1,1,1,12,9,8,15};
struct Con{ alignas(32) double g[W]; atomic<int> rc{0}; bool st=false; char k; int n=0; long long a[4*M+6]; Con(){memset(g,0,sizeof g);} };
struct CP{ Con*p=nullptr; CP(){} CP(Con*q):p(q){inc();} CP(const CP&o):p(o.p){inc();} CP(CP&&o)noexcept:p(o.p){o.p=nullptr;} CP&operator=(CP o){swap(p,o.p);return*this;} ~CP(){ if(p&&!p->st&&p->rc.fetch_sub(1)==1) delete p; } void inc(){ if(p&&!p->st) p->rc.fetch_add(1);} Con*operator->()const{return p;} };
static string name(const Con*c){ string s(1,c->k); for(int i=0;i<c->n;i++) s+=" "+to_string(c->a[i]); return s; }
static void setn(Con*c,char k,initializer_list<long long> l){ c->k=k; c->n=0; for(auto x:l) c->a[c->n++]=x; }
static inline u64 rowm(int i){return u64(F-1)<<(M*i);} static inline u64 colm(int j){u64 r=0;for(int i=0;i<M;i++)r|=1ull<<(i*M+j);return r;}
static void addm(Con*c,u64 m,double f){ for(;m;m&=m-1) c->g[__builtin_ctzll(m)]+=f; }
static void addR(Con*c,int i,double f){addm(c,rowm(i),f);} static void addL(Con*c,int j,double f){addm(c,colm(j),f);}
double HT=1e-10; int FD=0; double C=24,T=27,EPS=1e-11,QT=1e-6; int KD=25,SBR=1,SYM=0,PK=1; double LAM=3,PRU=20,SP=0,ZP=0,BP=2,ZM=0,SQ=0.15; u64 SEED=0; 
vector<CP> statics;
static inline double val(const Con*c,const double*w){ double s=c->g[N]; for(int k=0;k<N;k++) s+=c->g[k]*w[k]; return s; }
struct Tab{ int nb[N]; int pos[N]; alignas(32) double c[W]; vector<double> A; vector<int> bas; vector<const Con*> f; int bad=-1; // var ids: <N structural, N+slot slack of f[slot]
  double*row(int i){return A.data()+i*W;} const double*row(int i)const{return A.data()+i*W;} int m()const{return bas.size();} double z()const{return c[N];}
  void init(){ memset(c,0,sizeof c); for(int j=0;j<N;j++){nb[j]=j;pos[j]=-(j+1);c[j]=(j%M==0);} }
  void addrow(const Con*g){ double r[W]={}; r[N]=g->g[N]; for(int k=0;k<N;k++) if(g->g[k]!=0){ double v=g->g[k]; if(pos[k]<0) r[-pos[k]-1]+=v; else { const double*q=row(pos[k]); for(int j=0;j<W;j++) r[j]+=v*q[j]; } }
    bas.push_back(N+(int)f.size()); f.push_back(g); A.insert(A.end(),r,r+W); }
  void pivot(int i,int j){ double*p=row(i); double inv=1/p[j]; int out=bas[i],in=nb[j]; alignas(32) double r[W]; for(int k=0;k<W;k++) r[k]=-p[k]*inv; r[j]=inv; int mm=m();
    for(int t=0;t<mm;t++) if(t!=i){ double*q=row(t); double fv=q[j]; if(fv==0) continue; q[j]=0; for(int k=0;k<W;k++) q[k]+=fv*r[k]; }
    double fv=c[j]; c[j]=0; for(int k=0;k<W;k++) c[k]+=fv*r[k]; memcpy(p,r,sizeof r); bas[i]=in; nb[j]=out; if(in<N) pos[in]=i; if(out<N) pos[out]=-(j+1); }
  bool primal(){ for(int it=0;it<500;it++){ int j=-1; double bc=1e-11; for(int k=0;k<N;k++) if(c[k]>bc){bc=c[k];j=k;} if(j<0) return true; int i=-1; double br=1e100; for(int t=0;t<m();t++) if(row(t)[j]<-1e-11){ double q=-row(t)[N]/row(t)[j]; if(q<br){br=q;i=t;} } if(i<0) return false; pivot(i,j);} return false; }
  int dual(double cut){ for(int it=0;it<400;it++){ if(z()<=cut) return 1; int i=-1; double bb=-1e-10; int mm=m(); if(it<200){ for(int t=0;t<mm;t++) if(row(t)[N]<bb){bb=row(t)[N];i=t;} } else { int id=INT_MAX; for(int t=0;t<mm;t++) if(row(t)[N]<-1e-10&&bas[t]<id){id=bas[t];i=t;} }
      if(i<0) return 1; int j=-1; double br=1e100,ba=0; const double*r=row(i); for(int k=0;k<N;k++) if(r[k]>1e-9){ double q=max(0.0,-c[k])/r[k]; if(q<br-1e-12||(q<br+1e-12&&r[k]>ba)){br=q;j=k;ba=r[k];} } if(j<0){bad=i;return 0;} pivot(i,j);} return -1; }
  bool honest(int r,double cut)const{ double P[N+1]={}; const double*l; if(r==0){ int id=bas[bad]; if(id<N) P[id]=1; else for(int k=0;k<=N;k++)P[k]=f[id-N]->g[k]; l=row(bad); } else { for(int k=0;k<N;k++) P[k]=(k%M==0); l=c; }
    double big=1; for(int j=0;j<N;j++){ double v=-l[j]; if(v<-1e-9) return false; if(nb[j]<N||v<=0) continue; const Con*o=f[nb[j]-N]; big=max(big,v); for(int k=0;k<=N;k++) P[k]+=v*o->g[k]; }
    for(int k=0;k<N;k++) if(P[k]>1e-8*big) return false; return r==0? P[N]<-1e-7*big : P[N]<=cut+HT*big; }
  void rebuild(){ Tab t; t.init(); vector<const Con*> o=f; for(int i=0;i<(int)o.size();i++){ t.addrow(o[i]); if(i==M-1) t.primal(); } *this=move(t); } // slots 0..M-1 are always U facts
  void sol(double*w)const{ for(int k=0;k<N;k++) w[k]=pos[k]<0?0:max(0.0,row(pos[k])[N]); }
  void shrink(double loose){ // drop loose basic slacks (keep the M caps)
    vector<int> mp(f.size(),-1); vector<char> keep(f.size(),1); for(int t=0;t<m();t++) if(bas[t]>=N+M&&row(t)[N]>loose) keep[bas[t]-N]=0; vector<const Con*> nf; for(size_t s=0;s<f.size();s++) if(keep[s]){mp[s]=nf.size();nf.push_back(f[s]);} if(nf.size()==f.size()) return;
    int o=0; for(int t=0;t<m();t++){ if(bas[t]>=N&&!keep[bas[t]-N]) continue; if(o!=t) memcpy(row(o),row(t),sizeof(double)*W); int id=bas[t]; if(id<N) pos[id]=o; else id=N+mp[id-N]; bas[o]=id; o++; } bas.resize(o); A.resize((size_t)o*W); for(int j=0;j<N;j++) if(nb[j]>=N) nb[j]=N+mp[nb[j]-N]; f.swap(nf); }
};
static inline double noise(u64 a,u64 b){ u64 x=(a*0x9E3779B97F4A7C15ull)^(b*0xC2B2AE3D27D4EB4Full)^(SEED*0x165667B19E3779F9ull); x^=x>>31; x*=0xBF58476D1CE4E5B9ull; x^=x>>29; return SEED?(x>>11)*0x1p-53:0; }
struct Box{ u64 m; double lo,hi; };
struct Node{ Tab t; vector<CP> own; u64 zer=0; vector<Box> bx; int depth=0; long long id=0; double wt=1; };
static void getbox(const vector<Box>&bx,u64 m,double&lo,double&hi){ lo=0; hi=M*C; bool rw=false; for(int i=0;i<M;i++) if(m==rowm(i)) {hi=C;rw=true;} for(auto&b:bx) if(b.m==m){lo=max(lo,b.lo);hi=min(hi,b.hi);} else if(rw&&b.m==rowm(0)) lo=max(lo,b.lo); } // R_i>=R_0 always
atomic<long long> nodes{0},leaves{0},trouble{0},noviol{0},feas{0},multi{0},lps{0},nid{1}; atomic<int> maxd{0}; atomic<bool> stopf{false}; mutex io; double prog=0; mutex pm; FILE*cert=nullptr;
static double LS[M]; u64 ROWS[M];
// energy fact: sum_{j in J} L_j^2 <= sum_k Z_k^2 for a partition Z of the cells of columns J
static Con* energy(const double*L,int J,const u64*Z,const vector<Box>&bx){ Con*c=new Con; c->k='E'; c->a[c->n++]=J; for(int j=0;j<M;j++) if(J>>j&1){ double t=rg(L[j]); addL(c,j,-2*t); c->g[N]+=t*t; c->a[c->n++]=ig(t);} int n=__builtin_popcount(J); for(int k=0;k<n;k++){ double lo,hi; getbox(bx,Z[k],lo,hi); addm(c,Z[k],lo+hi); c->g[N]-=lo*hi; c->a[c->n++]=Z[k]; c->a[c->n++]=ig(lo); c->a[c->n++]=ig(hi);} return c; }
static Con* boxf(u64 m,int side,double v){ Con*c=new Con; setn(c,'B',{(long long)m,side,ig(v)}); addm(c,m,side?1:-1); c->g[N]=side?-v:v; return c; }
struct Buf{ string s; ~Buf(){flush();} void flush(){ if(cert&&!s.empty()){ lock_guard<mutex> g(io); if(fwrite(s.data(),1,s.size(),cert)!=s.size()) puts("CERTIFICATE WRITE FAILED");} s.clear(); } void add(const string&x){ s+=x; if(s.size()>1<<16) flush(); } };
static void leafout(Buf&B,long long id,const Tab&t,int r){ if(!cert) return; auto nm=[&](int v){ return v<N?"w "+to_string(v):name(t.f[v-N]); }; string o="L "+to_string(id)+(r==0?" I | "+nm(t.bas[t.bad]):" O | -"); const double*l=r==0?t.row(t.bad):t.c; for(int j=0;j<N;j++) if(-l[j]>1e-10) o+=" | "+nm(t.nb[j]); B.add(o+"\n"); }
static int solve(Tab&t,double cut){ lps++; int s=t.dual(cut); for(int tr=0;tr<2;tr++){ if(s==0? t.honest(0,cut) : s==1&&(t.z()>cut||t.honest(1,cut))) return s; if(tr==0){ t.rebuild(); s=t.dual(cut);} } trouble++; if(t.z()<=cut||s==0) t.c[N]=cut+1e-3*C; return 1; }
// separate: own facts not in tableau, statics, energy tangent. rounds limited
static int settle(Tab&t,vector<CP>&own,const vector<Box>&bx,double cut,int rounds){ int s=solve(t,cut); for(int r=0;r<rounds&&s==1&&t.z()>cut;r++){ double w[N]; t.sol(w); double L[M]={},R[M]={}; for(int i=0;i<M;i++)for(int j=0;j<M;j++){L[j]+=w[i*M+j];R[i]+=w[i*M+j];}
    const bool nr=t.z()<T+1e-5; const double vt=nr?-1e-9:-1e-6; vector<pair<double,const Con*>> v; for(auto&c:statics){ double x=val(c.p,w); if(x<vt) v.push_back({x,c.p}); } for(auto&c:own){ double x=val(c.p,w); if(x<vt) v.push_back({x,c.p}); }
    double lhs=0,rhs=0; for(int j=0;j<M;j++) lhs+=L[j]*L[j]; for(int i=0;i<M;i++){ double lo,hi; getbox(bx,ROWS[i],lo,hi); rhs+=(lo+hi)*R[i]-lo*hi; }
    bool q=lhs>rhs+(nr?1e-9:QT); if(!q&&v.empty()) break; if(v.size()>6){ nth_element(v.begin(),v.begin()+6,v.end()); v.resize(6);} for(auto&x:v) t.addrow(x.second);
    if(q){ Con*c=energy(L,F-1,ROWS,bx); own.push_back(CP(c)); t.addrow(c); } s=solve(t,cut); } return s; }
struct Cand{ double sc; double pc=2; vector<CP> ch; };
static double minsq(const double*w,int J,int*as){ // exact min of sum of squares over assignments of the nonzero cells in columns J to |J| machines
  vector<pair<double,int>> v; double S=0; int n=__builtin_popcount(J); for(int k=0;k<N;k++) if((J>>(k%M)&1)&&w[k]>1e-9){v.push_back({w[k],k});S+=w[k];} sort(v.rbegin(),v.rend()); double best=1e18; double l[M]={}; int cur[N]; long long cnt=0; for(int k=0;k<N;k++) as[k]=0;
  function<void(size_t,double)> f=[&](size_t i,double rem){ if(++cnt>200000) return; if(i==v.size()){ double q=0; for(int k=0;k<n;k++) q+=l[k]*l[k]; if(q<best-1e-9){best=q; for(size_t z=0;z<v.size();z++) as[v[z].second]=cur[z];} return;}
    double s[M]; copy(l,l+n,s); sort(s,s+n); int k=1; double acc=s[0]; while(k<n){ if(s[k]*k-acc>=rem) break; acc+=s[k]; k++; } double lev=(acc+rem)/k,lb=k*lev*lev; for(int z=k;z<n;z++) lb+=s[z]*s[z]; if(lb>=best-1e-9) return;
    int o[M]; iota(o,o+n,0); sort(o,o+n,[&](int a,int b){return l[a]<l[b];}); for(int z=0;z<n;z++){ int j=o[z]; if(z&&fabs(l[j]-l[o[z-1]])<1e-12) continue; l[j]+=v[i].first; cur[i]=j; f(i+1,rem-v[i].first); l[j]-=v[i].first; } };
  f(0,S); return best; }
static double minmax(const double*w,int J,int n,int*as,double target){ // min makespan of the nonzero cells in columns J on n machines, stop below target
  vector<pair<double,int>> v; double S=0; for(int k=0;k<N;k++) if((J>>(k%M)&1)&&w[k]>1e-9){v.push_back({w[k],k});S+=w[k];} if(S/n>target) return 1e9; sort(v.rbegin(),v.rend()); double best=target; bool got=false; double l[M]={}; int cur[N]; int cnt=0;
  function<void(size_t,double)> f=[&](size_t i,double slack){ if(++cnt>4000) return; if(i==v.size()){ double q=0; for(int k=0;k<n;k++) q=max(q,l[k]); if(q<best-1e-9){best=q;got=true; for(size_t z=0;z<v.size();z++) as[v[z].second]=cur[z];} return;}
    for(int j=0;j<n;j++){ bool dup=false; for(int k=0;k<j;k++) if(fabs(l[k]-l[j])<1e-12) dup=true; if(dup||l[j]+v[i].first>=best-1e-9) continue; l[j]+=v[i].first; cur[i]=j; f(i+1,slack); l[j]-=v[i].first; } };
  f(0,0); return got?best:1e9; }
// tie-breaking among lines whose earlier key cells are known zero. sq=0: rows i,i+1 (i>k) by column k; sq=1: columns j,j+1 (j>=k) by row k
int TP=1,NV=5; double TPC=0; int TB=1,TD=0,KT=60;
static bool lic(u64 z,int sq,int i,int k){ for(int h=sq;h<k;h++) for(int d=0;d<2;d++){ int c=sq?h*M+i+d:(i+d)*M+h; if(!(z>>c&1)) return false; } return true; }
static u64 closure(u64 z,vector<CP>*out,u64 old){ for(bool ch=true;ch;){ ch=false; for(int sq=0;sq<2;sq++) for(int k=sq;k<M;k++) for(int i=max(1,sq?k:k+1);i+1<M;i++) if(lic(z,sq,i,k)){ int a=sq?k*M+i:i*M+k,b=sq?a+1:a+M; if((z>>a&1)&&!(z>>b&1)){z|=1ull<<b;ch=true;} } }
  if(out) for(int sq=0;sq<2;sq++) for(int k=sq;k<M;k++) for(int i=max(1,sq?k:k+1);i+1<M;i++) if(k>sq&&lic(z,sq,i,k)&&!lic(old,sq,i,k)){ Con*c=new Con; setn(c,'T',{sq,i,k}); int a=sq?k*M+i:i*M+k,b=sq?a+1:a+M; c->g[a]=1; c->g[b]=-1; out->push_back(CP(c)); } return z; }
static void expand(Node&n,vector<Node>&out,Buf&B){ out.clear(); nodes++; double cut=n.depth<FD?T-1e-6:T+EPS; /* FD: force that many levels of splits (used with paths= only) */ int s=settle(n.t,n.own,n.bx,cut,30);
  auto closed=[&](double wt){ lock_guard<mutex> g(pm); prog+=wt; };
  double tol=1e-6*C; for(int guard=0;;guard++){
  if(s==0||n.t.z()<=cut){ leaves++; leafout(B,n.id,n.t,s); closed(n.wt); return; }
  double w[N]; n.t.sol(w); double L[M]={},R[M]={}; for(int i=0;i<M;i++)for(int j=0;j<M;j++){L[j]+=w[i*M+j];R[i]+=w[i*M+j];}
  vector<Cand> cs; struct Raw{double sc;int side,p,q,s,t;}; vector<Raw> raw;
  for(int side=0;side<2;side++) for(int p=0;p<M;p++) for(int q=0;q<M;q++) if(p!=q){ double gap=side?R[p]-R[q]:L[p]-L[q]; if(gap<tol) continue; double A[F],Bq[F]; int zA=0,zB=0; A[0]=Bq[0]=0;
    for(int k=0;k<M;k++){ if((side?w[p*M+k]:w[k*M+p])<1e-9) zA|=1<<k; if((side?w[q*M+k]:w[k*M+q])<1e-9) zB|=1<<k; }
    for(int s=1;s<F;s++){ int k=__builtin_ctz(s); A[s]=A[s&(s-1)]+(side?w[p*M+k]:w[k*M+p]); Bq[s]=Bq[s&(s-1)]+(side?w[q*M+k]:w[k*M+q]); }
    for(int s=1;s<F;s++) if(!(s&zA)) for(int t=1;t<F;t++) if(!(t&zB)){ double d=A[s]-Bq[t]; double v=min(d,gap-d); if(v<tol) continue; raw.push_back({v*(1+SQ*(2+M-__builtin_popcount(s)-__builtin_popcount(t)))*(1+0.05*noise(n.id*64+p*8+q,s*64+t+side*4096)),side,p,q,s,t}); } }
  sort(raw.begin(),raw.end(),[](const Raw&a,const Raw&b){return a.sc>b.sc;}); int kd=n.depth<TD?KT:KD; if((int)raw.size()>kd) raw.resize(kd);
  for(auto&r:raw){ Con*c1=new Con,*c2=new Con; for(int k=0;k<M;k++){ if(r.s>>k&1){int id=r.side?r.p*M+k:k*M+r.p; c1->g[id]-=1; c2->g[id]+=1;} if(r.t>>k&1){int id=r.side?r.q*M+k:k*M+r.q; c1->g[id]+=1; c2->g[id]-=1;} } if(r.side){addR(c2,r.p,-1);addR(c2,r.q,1);} else {addL(c2,r.p,-1);addL(c2,r.q,1);}
    setn(c1,r.side?'R':'C',{r.p,r.q,r.s,r.t,0}); setn(c2,r.side?'R':'C',{r.p,r.q,r.s,r.t,1}); Cand c; c.sc=r.sc; c.pc=__builtin_popcount(r.s)+__builtin_popcount(r.t); c.ch={CP(c1),CP(c2)}; cs.push_back(move(c)); }
  for(int i=0;i<M;i++) for(int j=0;j<M;j++){ int id=i*M+j; double x=w[id]; if(x<tol) continue; double g=0; for(int k=0;k<M;k++) g=max(g,max(L[j]-L[k],R[i]-R[k])); if(g-x<tol) continue; Con*a=new Con,*b=new Con; setn(a,'Z',{id,0}); a->g[id]=-1; setn(b,'Z',{id,1}); b->g[id]=1; Cand c; c.sc=min(x,g-x); c.pc=ZP; c.ch={CP(a),CP(b)}; cs.push_back(move(c)); }
  { double mr=*max_element(R,R+M); if(TP&&mr<C*(1-1e-4)){ Cand c; c.sc=C-mr; c.pc=TPC; for(int g=0;g<M;g++){ Con*x=new Con; x->k='P'; x->a[x->n++]=F-1; for(int h=0;h<M;h++) x->a[x->n++]=ROWS[h]; x->a[x->n++]=g; addR(x,g,1); x->g[N]=-C; c.ch.push_back(CP(x)); } cs.push_back(move(c)); } }
  if(PK&&(PK>1||cs.empty())) for(int J=1;J<F-1;J+=2){ int nn=__builtin_popcount(J); if(nn<3) continue; int as[N]={}; double thr=L[0]*RD[nn]/RN[nn]; double mk=minmax(w,J,nn,as,thr-1e-5*C); if(mk>1e8) continue; double gl[M]={}; for(int k=0;k<N;k++) if((J>>(k%M)&1)&&w[k]>1e-9) gl[as[k]]+=w[k]; int mi=min_element(gl,gl+nn)-gl; u64 Z[M]={}; for(int k=0;k<N;k++) if(J>>(k%M)&1) Z[w[k]>1e-9?as[k]:mi]|=1ull<<k;
      Cand c; c.sc=thr-mk; for(int g=0;g<nn;g++){ Con*x=new Con; x->k='P'; x->a[x->n++]=J; for(int h=0;h<nn;h++) x->a[x->n++]=Z[h]; x->a[x->n++]=g; addm(x,Z[g],RN[nn]); addL(x,0,-RD[nn]); c.ch.push_back(CP(x)); } cs.push_back(move(c)); }
  double qL=0,qR=0; for(int j=0;j<M;j++) qL+=L[j]*L[j]; for(int i=0;i<M;i++) qR+=R[i]*R[i];
  auto boxcand=[&](const u64*Z,int nn,double bg=1e-7){ int bi=-1; double ba=0; for(int k=0;k<nn;k++){ double lo,hi,z=0; getbox(n.bx,Z[k],lo,hi); for(int c=0;c<N;c++) if(Z[k]>>c&1) z+=w[c]; double g=(z-lo)*(hi-z); if(hi-lo<2.5/G||g<=bg) continue; bg=g;bi=k; double at=rg(z); if(at<=lo||at>=hi||min(at-lo,hi-at)<0.02*(hi-lo)) at=rg(0.75*z+0.25*(lo+hi)/2); if(at<=lo||at>=hi) at=rg((lo+hi)/2); ba=at; } if(bi>=0){ Cand c; c.sc=0; c.pc=BP; c.ch={CP(boxf(Z[bi],0,ba)),CP(boxf(Z[bi],1,ba))}; cs.push_back(move(c)); return true;} return false; };
  bool qv=qL>qR+QT; if(qv||cs.empty()) { u64 Z[M]; copy(ROWS,ROWS+M,Z); if(qv) boxcand(Z,M); }
  if(cs.empty()&&tol>1e-7){ tol=1e-9*C; continue; }
  if(cs.empty()){ // multi-machine energy violation
    bool done=false; int as[N]; double tot=minsq(w,F-1,as); if(tot<qL-1e-6){ int bJ=0; double bv=0; u64 bZ[M]; for(int J=1;J<F;J++){ int nn=__builtin_popcount(J); if(nn<3) continue; double q=0; for(int j=0;j<M;j++) if(J>>j&1) q+=L[j]*L[j]; double mq=minsq(w,J,as); double v=(q-mq)/(nn*nn); if(q-mq>1e-6&&v>bv){ bv=v;bJ=J; double gl[M]={}; for(int k=0;k<N;k++) if((J>>(k%M)&1)&&w[k]>1e-9) gl[as[k]]+=w[k]; int mi=min_element(gl,gl+nn)-gl; for(int k=0;k<M;k++) bZ[k]=0; for(int k=0;k<N;k++) if(J>>(k%M)&1) bZ[w[k]>1e-9?as[k]:mi]|=1ull<<k; } }
      if(bJ){ multi++; int nn=__builtin_popcount(bJ); Con*c=energy(L,bJ,bZ,n.bx); if(val(c,w)<-1e-6&&guard<40){ n.own.push_back(CP(c)); n.t.addrow(c); s=settle(n.t,n.own,n.bx,cut,30); continue; } delete c; done=boxcand(bZ,nn); } }
    if(!done&&guard<40){ bool ad=false; for(const double*tp:{(const double*)LS,(const double*)L}){ Con*e=energy(tp,F-1,ROWS,n.bx); if(val(e,w)<-1e-10){ n.own.push_back(CP(e)); n.t.addrow(e); ad=true; } else delete e; } if(ad){ s=settle(n.t,n.own,n.bx,cut,30); continue; } }
    if(!done&&tot>=qL-1e-6&&n.t.z()<T+1e-5) done=boxcand(ROWS,M,1e-13); // within tolerance of a feasible point: shrink the row boxes
    if(!done){ noviol++; bool fe=tot>=qL-1e-6; if(fe) feas++; if(noviol<6||(fe&&feas<4)){ lock_guard<mutex> g(io); printf("UNRESOLVED node: X=%.7f Q=%.7f minQ=%.7f rowQ=%.7f %s\n",n.t.z(),qL,tot,qR,fe?"*** FEASIBLE POINT ***":"(tolerance)"); for(int i=0;i<M;i++){for(int j=0;j<M;j++)printf(" %.5f",w[i*M+j]);printf("  | %.5f\n",R[i]);} fflush(stdout);} return; } }
  if(ZM){ bool z=false,zp=false; for(auto&c:cs) if(c.ch[0]->k=='Z'){ z=true; if(c.ch[0]->a[0]%M==0) zp=true; } if(zp||(z&&ZM>1)) cs.erase(remove_if(cs.begin(),cs.end(),[&](const Cand&c){ return c.ch[0]->k!='Z'||(zp&&c.ch[0]->a[0]%M!=0); }),cs.end()); }
  n.t.shrink(1e-3); if(n.own.size()>400){} 
  double z0=n.t.z(),D=z0-T; double bs=1e18; struct Res{int r;double z;Tab t;vector<CP> own;}; vector<Res> best; const Cand*bc=nullptr; vector<Res> cur;
  for(auto&c:cs){ double sco=c.pc*SP; cur.clear(); bool any=false; for(auto&g:c.ch){ Res k; k.t=n.t; if(!(g->k=='Z'&&g->a[1])) k.t.addrow(g.p); vector<Box> bx2; const vector<Box>*bx=&n.bx; if(g->k=='B'){ bx2=n.bx; double v=g->a[2]/G; bx2.push_back({(u64)g->a[0],g->a[1]?v:0,g->a[1]?M*C:v}); bx=&bx2; for(const double*tp:{(const double*)L,(const double*)LS}){ Con*e=energy(tp,F-1,ROWS,bx2); k.own.push_back(CP(e)); k.t.addrow(e);} }
      if(TB&&g->k=='Z'&&!g->a[1]){ size_t o=k.own.size(); closure(n.zer|1ull<<g->a[0],&k.own,n.zer); for(;o<k.own.size();o++) if(val(k.own[o].p,w)<-1e-6) k.t.addrow(k.own[o].p); }
      if(g->k=='Z'&&g->a[1]){ int id=g->a[0],i=id/M,j=id%M; for(int sd=0;sd<2;sd++) for(int q=0;q<M;q++) if(q!=(sd?i:j)){ Con*e=new Con; setn(e,'W',{id,sd,q}); e->g[id]=1; if(sd){addR(e,i,-1);addR(e,q,1);} else {addL(e,j,-1);addL(e,q,1);} k.own.push_back(CP(e)); if(val(e,w)<-1e-6) k.t.addrow(e); } }
      k.r=settle(k.t,k.own,*bx,cut,SBR); k.z=k.t.z(); if(k.r==0||k.z<=cut) k.z=-1; else { any=true; sco+=exp(-LAM*min(1.0,max(0.0,z0-k.z)/D)); } cur.push_back(move(k)); if(sco>=bs) break; }
    if(cur.size()==c.ch.size()&&sco<bs){ bs=sco; swap(best,cur); bc=&c; if(!any) break; } }
  int nc=bc->ch.size(); long long a=nid.fetch_add(nc); if(cert) B.add("N "+to_string(n.id)+" "+to_string(a)+" "+name(bc->ch[0].p)+"\n"); bool any=false;
  for(int i=0;i<nc;i++){ Res&k=best[i]; if(k.z<0){ leafout(B,a+i,k.t,k.r); closed(n.wt/nc); continue; } any=true; Node x; x.t=move(k.t); double ww[N]; x.t.sol(ww); for(auto&e:n.own) if(e->k!='E'||val(e.p,ww)<PRU||find(x.t.f.begin(),x.t.f.end(),(const Con*)e.p)!=x.t.f.end()) x.own.push_back(e); x.own.push_back(bc->ch[i]); for(auto&e:k.own) x.own.push_back(e); x.bx=n.bx; const Con*g=bc->ch[i].p; x.zer=n.zer; if(TB&&g->k=='Z'&&!g->a[1]) x.zer=closure(n.zer|1ull<<g->a[0],nullptr,0); if(g->k=='B'){ double v=g->a[2]/G; bool f=false; for(auto&b:x.bx) if(b.m==(u64)g->a[0]){ f=true; if(g->a[1]) b.lo=max(b.lo,v); else b.hi=min(b.hi,v);} if(!f){ double lo,hi; getbox(n.bx,(u64)g->a[0],lo,hi); if(g->a[1]) lo=v; else hi=v; x.bx.push_back({(u64)g->a[0],lo,hi}); } }
    x.depth=n.depth+1; x.id=a+i; x.wt=n.wt/nc; out.push_back(move(x)); }
  if(!any) leaves++; sort(out.begin(),out.end(),[](const Node&a,const Node&b){return a.t.z()>b.t.z();}); return; } }
int main(int argc,char**argv){ map<string,string> o; for(int i=1;i<argc;i++){ string s=argv[i]; size_t e=s.find('='); o[s.substr(0,e)]=e==string::npos?"1":s.substr(e+1);} auto get=[&](const char*k,double d){return o.count(k)?atof(o[k].c_str()):d;};
  bool gz=false; T=get("T",27); C=get("C",24); double tl=get("tl",50); int th=get("th",5); KD=get("KD",25); SBR=get("SBR",1); SYM=get("SYM",0); PK=get("PK",1); LAM=get("LAM",3); PRU=get("PRU",20); SP=get("SP",0.05); TB=get("TB",1); TP=get("TP",1); NV=get("NV",5); TPC=get("TPC",0); TD=get("TD",0); KT=get("KT",60); ZP=get("ZP",0); BP=get("BP",2); ZM=get("ZM",0); SQ=get("SQ",0.15); SEED=get("seed",0); int DD=get("D",1); double lo0=get("lo",0),hi0=get("hi",C); if(o.count("cert")) { string f=o["cert"]; gz=f.size()>3&&f.substr(f.size()-3)==".gz"; cert=gz?popen(("gzip -1 > \""+f+"\"").c_str(),"wb"):fopen(f.c_str(),"wb"); if(!cert){puts("cannot write certificate");return 1;} } EPS=get("eps",1e-9); HT=get("HT",1e-10); FD=get("FD",0);
  for(int i=0;i<M;i++) ROWS[i]=rowm(i); double as=get("a0",C-(T-C)*5/3.0); LS[0]=T; for(int j=1;j<M;j++) LS[j]=rg(((M-1)*C+as-T)/(M-1));
  auto S=[&](Con*c){ c->st=true; statics.push_back(CP(c)); }; Node r; r.t.init();
  for(int i=0;i<M;i++){ Con*c=new Con; c->st=true; setn(c,'U',{i}); addR(c,i,-1); c->g[N]=C; r.t.addrow(c); statics.push_back(CP(c)); }
  // S kinds: 0 i: R_{i+1}>=R_i ; 1 j: L_j>=L_{j+1}; 2 i: R_i>=R_0 ; 3 j: L_0>=L_j ; 4 i: w[i][0]>=w[i+1][0]; 5 j: w[1][j]>=w[1][j+1]; 6: R_{M-1}>=C
  auto SS=[&](int k,int i){ Con*c=new Con; setn(c,'S',{k,i}); if(k==0){addR(c,i+1,1);addR(c,i,-1);} if(k==1){addL(c,i,1);addL(c,i+1,-1);} if(k==2){addR(c,i,1);addR(c,0,-1);} if(k==3){addL(c,0,1);addL(c,i,-1);} if(k==4){c->g[i*M]=1;c->g[(i+1)*M]=-1;} if(k==5){c->g[M+i]=1;c->g[M+i+1]=-1;} if(k==6){addR(c,M-1,1);c->g[N]=-C;} S(c); };
  if(SYM==0){ for(int i=0;i+1<M;i++) SS(0,i); SS(6,0);} else { for(int i=1;i<M;i++) SS(2,i); for(int i=1;i+1<M;i++) SS(4,i);} if(SYM==0||SYM==2) for(int j=0;j+1<M;j++) SS(1,j); else { for(int j=1;j<M;j++) SS(3,j); for(int j=1;j+1<M;j++) SS(5,j);} 
  if(get("K",1)) for(int i=0;i<M;i++) for(int j=1;j<M;j++){ Con*c=new Con; setn(c,'K',{i,j}); addL(c,j,1); c->g[i*M]-=1; S(c); }
  { static const int VT[7][5][4]={{},{},{},{{4,3,1,0},{6,3,0,1}},{{3,2,1,0},{12,4,0,2},{1101,1000,633,-133}},{{8,5,3,0},{20,5,0,3},{76,50,31,-1},{49,50,49,-10},{31,50,76,-19}},{{35,18,11,1},{30,6,0,4},{13094,10000,9268,-1029},{9261,10000,13103,-2307},{6125,10000,19375,-3875}}}; int q=0; for(auto&v:VT[M]) if(v[0]&&q++<NV){ Con*c=new Con; setn(c,'V',{q-1}); addL(c,0,-v[1]); addR(c,0,-v[2]); for(int i=0;i<M;i++) addR(c,i,-v[3]); c->g[N]=v[0]*C; double s=1.0/v[1]; for(int k=0;k<=N;k++) c->g[k]*=s; S(c); } }
  if(get("GF",1)) for(int J=1;J<F-1;J+=2){ int nn=__builtin_popcount(J); if(nn<3) continue; for(int s=0;s<F;s++) if(__builtin_popcount(s)==M-nn+1){ Con*c=new Con; setn(c,'G',{J,s}); for(int i=0;i<M;i++) for(int j=0;j<M;j++) if(J>>j&1) c->g[i*M+j]+=(s>>i&1?nn*(nn-1):0)-(nn-2); addL(c,0,-nn); S(c); } }
  if(DD) for(int J=1;J<F-1;J+=2){ int nn=__builtin_popcount(J); if(nn<2) continue; int del=M-nn; for(int s=0;s<F;s++) if(__builtin_popcount(s)==del+1){ Con*c=new Con; setn(c,'D',{J,s}); for(int i=0;i<M;i++) if(s>>i&1) for(int j=0;j<M;j++) if(J>>j&1) c->g[i*M+j]+=RN[nn]; addL(c,0,-RD[nn]); S(c); } }
  if(cert) fprintf(cert,"H %d %d %lld %lld %d\n",M,GG,ig(C),ig(T),SYM);
  if(!r.t.primal()){puts("root fail");return 1;}
  r.own.push_back(CP(energy(LS,F-1,ROWS,r.bx))); r.t.addrow(r.own.back().p); for(auto&c:statics) if(c->k=='S') r.t.addrow(c.p);
  if(o.count("reg")){ stringstream ss(o["reg"]); string t; while(getline(ss,t,',')){ int c,v; if(sscanf(t.c_str(),"%d:%d",&c,&v)!=2){puts("bad region");return 1;} if(cert) fprintf(cert,"A Z %d %d\n",c,v); // region assumption: cell c is zero (0) or positive (1)
    if(v==0){ Con*e=new Con; setn(e,'Z',{c,0}); e->g[c]=-1; r.own.push_back(CP(e)); r.t.addrow(e); u64 z=closure(r.zer|1ull<<c,&r.own,r.zer); r.zer=z; } else { int i=c/M,j=c%M; for(int sd=0;sd<2;sd++) for(int q=0;q<M;q++) if(q!=(sd?i:j)){ Con*e=new Con; setn(e,'W',{c,sd,q}); e->g[c]=1; if(sd){addR(e,i,-1);addR(e,q,1);} else {addL(e,j,-1);addL(e,q,1);} r.own.push_back(CP(e)); r.t.addrow(e); } } } }
  if(o.count("paths")){ // re-solve single cases listed in a .bad file of check_rest.py; writes "S id" blocks for a patch file
    ifstream in(o["paths"]); FILE*out=fopen(o["out"].c_str(),"ab"); string l,x; int nb=0,bad=0; while(getline(in,l)){ if(l[0]=='X'){x=l;continue;} if(l[0]!='L') continue; long long lid=atoll(l.c_str()+2); Node n=r; stringstream ss(x); string tok; vector<vector<string>> f(1); while(ss>>tok) if(tok=="|") f.emplace_back(); else f.back().push_back(tok);
      for(size_t q=1;q<f.size();q++){ char k=f[q][0][0]; vector<long long> a; for(size_t z=1;z<f[q].size();z++) a.push_back(atoll(f[q][z].c_str())); auto put=[&](Con*c){ n.own.push_back(CP(c)); n.t.addrow(c); };
        if(k=='Z'&&a[1]){ int c=a[0],i=c/M,j=c%M; for(int sd=0;sd<2;sd++) for(int u=0;u<M;u++) if(u!=(sd?i:j)){ Con*e=new Con; setn(e,'W',{c,sd,u}); e->g[c]=1; if(sd){addR(e,i,-1);addR(e,u,1);} else {addL(e,j,-1);addL(e,u,1);} put(e); } continue; }
        Con*c=new Con; c->k=k; for(auto v:a) c->a[c->n++]=v;
        if(k=='Z'){ c->g[a[0]]=-1; put(c); size_t o0=n.own.size(); u64 z=closure(n.zer|1ull<<a[0],&n.own,n.zer); n.zer=z; for(;o0<n.own.size();o0++) n.t.addrow(n.own[o0].p); }
        else if(k=='C'||k=='R'){ double sg=a[4]?1:-1; for(int b=0;b<M;b++){ if(a[2]>>b&1) c->g[k=='C'?b*M+a[0]:a[0]*M+b]+=sg; if(a[3]>>b&1) c->g[k=='C'?b*M+a[1]:a[1]*M+b]-=sg; } if(a[4]){ if(k=='C'){addL(c,a[0],-1);addL(c,a[1],1);} else {addR(c,a[0],-1);addR(c,a[1],1);} } put(c); }
        else if(k=='B'){ double v=a[2]/G; addm(c,a[0],a[1]?1:-1); c->g[N]=a[1]?-v:v; put(c); bool fd=false; for(auto&b:n.bx) if(b.m==(u64)a[0]){fd=true; if(a[1]) b.lo=max(b.lo,v); else b.hi=min(b.hi,v);} if(!fd){ double lo,hi; getbox(n.bx,a[0],lo,hi); if(a[1]) lo=v; else hi=v; n.bx.push_back({(u64)a[0],lo,hi}); } }
        else if(k=='P'){ int nn=a.size()-2; u64 m=a[1+a.back()]; if(nn==M){addm(c,m,1);c->g[N]=-C;} else {addm(c,m,RN[nn]);addL(c,0,-RD[nn]);} put(c); } else { puts("unknown path fact"); return 1; } }
      Con*e=energy(LS,F-1,ROWS,n.bx); n.own.push_back(CP(e)); n.t.addrow(e); nid=1; n.id=0; long long n0=nodes,v0=noviol; cert=out; fprintf(out,"S %lld\n",lid); { Buf B; vector<Node> loc,ch; loc.push_back(move(n)); while(!loc.empty()&&nodes-n0<200000&&noviol==v0){ Node y=move(loc.back()); loc.pop_back(); expand(y,ch,B); for(auto&w:ch) loc.push_back(move(w)); } if(!loc.empty()||noviol!=v0){ bad++; printf("case %lld not closed\n",lid); } else nb++; } }
    fclose(out); printf("sub-trees written %d, failed %d, nodes %lld\n",nb,bad,(long long)nodes); return bad?1:0; }
  Buf RB; vector<Node> st; { // scripted splits on R_0
    vector<double> cuts; if(o.count("cuts")){ stringstream ss(o["cuts"]); string t; while(getline(ss,t,',')) cuts.push_back(rg(atof(t.c_str()))); } if(lo0>0) cuts.push_back(rg(lo0)); if(hi0<C) cuts.push_back(rg(hi0)); sort(cuts.begin(),cuts.end()); Node cur=r; for(double v:cuts){ long long a=nid.fetch_add(2); if(cert) RB.add("N "+to_string(cur.id)+" "+to_string(a)+" "+name(boxf(ROWS[0],0,v))+"\n"); Node l=cur; for(int sd=0;sd<2;sd++){ Node x=cur; CP b(boxf(ROWS[0],sd,v)); x.own.push_back(b); x.t.addrow(b.p); double lo,hi; getbox(cur.bx,ROWS[0],lo,hi); if(sd) lo=v; else hi=v; x.bx.clear(); x.bx.push_back({ROWS[0],lo,hi}); CP e(energy(LS,F-1,ROWS,x.bx)); x.own.push_back(e); x.t.addrow(e.p); x.id=a+sd; x.depth=cur.depth+1; x.wt=cur.wt/2; if(sd) l=x; else st.push_back(x);} cur=l; } st.push_back(cur); }
  if(o.count("est")){ // Knuth estimate of the tree size by random dives
    vector<thread> ts; mutex mu; double s1=0,s2=0; long long cnt=0; auto t0=chrono::steady_clock::now(); vector<double> all; for(int k=0;k<th;k++) ts.emplace_back([&,k]{ mt19937_64 rn(12345+k); Buf B; vector<Node> ch; while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<tl){ double tot=0,w=1; Node n=st[0]; while(true){ tot+=w; expand(n,ch,B); if(ch.empty()) break; w*=ch.size(); n=move(ch[rn()%ch.size()]); } lock_guard<mutex> g(mu); s1+=tot; s2+=tot*tot; cnt++; all.push_back(tot);} }); for(auto&t:ts) t.join(); double av=s1/cnt; sort(all.rbegin(),all.rend()); printf("estimate %.4g +- %.2g nodes from %lld dives (largest single %.3g, median %.3g)\n",av,sqrt((s2/cnt-av*av)/cnt),cnt,all[0],all[cnt/2]); return 0; }
  RB.flush(); mutex mu; condition_variable cv; int busy=0; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; vector<thread> ts;
  for(int k=0;k<th;k++) ts.emplace_back([&]{ Buf B; vector<Node> loc,ch; while(true){ if(loc.empty()){ unique_lock<mutex> g(mu); cv.wait(g,[&]{return !st.empty()||busy==0||stopf;}); if(stopf||(st.empty()&&busy==0)){cv.notify_all();return;} loc.push_back(move(st.back())); st.pop_back(); busy++; }
      while(!loc.empty()&&!stopf){ Node n=move(loc.back()); loc.pop_back(); int md=maxd; while(n.depth>md&&!maxd.compare_exchange_weak(md,n.depth)); expand(n,ch,B); for(auto&x:ch) loc.push_back(move(x)); if(loc.size()>1){ unique_lock<mutex> g(mu); if((int)st.size()<th){ st.push_back(move(loc.front())); loc.erase(loc.begin()); cv.notify_one(); } } }
      { unique_lock<mutex> g(mu); if(stopf) for(auto&x:loc) st.push_back(move(x)); loc.clear(); busy--; if(busy==0) cv.notify_all(); } } });
  double rep=get("rep",20),next=rep; thread wd([&]{ while(el()<tl){ this_thread::sleep_for(chrono::milliseconds(50)); { lock_guard<mutex> g(mu); if(busy==0&&st.empty()) return; } if(el()>next){ next+=rep; lock_guard<mutex> g(pm); printf("  %.0fs nodes %lld prog %.6f noviol %lld multi %lld\n",el(),(long long)nodes,prog,(long long)noviol,(long long)multi); fflush(stdout);} } stopf=true; cv.notify_all(); });
  for(auto&t:ts) t.join(); wd.join(); double mb=0; for(auto&x:st) mb=max(mb,x.t.z()); if(cert&&(gz?pclose(cert):fclose(cert))!=0) puts("CERTIFICATE WRITE FAILED");
  if(o.count("dump")){ int q=0; for(auto&x:st){ if(q++>=atoi(o["dump"].c_str())) break; double w[N]; x.t.sol(w); printf("open node depth %d z %.5f rows %d own %zu\n",x.depth,x.t.z(),x.t.m(),x.own.size()); for(int i=0;i<M;i++){double R=0; for(int j=0;j<M;j++){printf(" %8.4f",w[i*M+j]);R+=w[i*M+j];} double lo,hi; getbox(x.bx,ROWS[i],lo,hi); printf("  | %.4f [%.4f %.4f]\n",R,lo,hi);} for(int j=0;j<M;j++){double L=0; for(int i=0;i<M;i++) L+=w[i*M+j]; printf(" %8.4f",L);} puts(""); for(auto&c:x.own) if(c->k!='E') printf("%s; ",name(c.p).c_str()); puts(""); } }
  printf("%s T=%g nodes %lld leaves %lld maxdepth %d noviol %lld feas %lld multi %lld trouble %lld lps %lld open %zu (max %.5f) %.1fs prog %.6f\n",stopf?"TIMEOUT":(noviol?"NOT-CLOSED(noviol)":"CLOSED"),T,(long long)nodes,(long long)leaves,(int)maxd,(long long)noviol,(long long)feas,(long long)multi,(long long)trouble,(long long)lps,st.size(),mb,el(),prog); }
