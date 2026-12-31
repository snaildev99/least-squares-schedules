// Independent exact verifier. usage: ver <file|file.xz> <patch or -> <outprefix> <workers> [Toverride]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <array>
#include <string>
#include <vector>
#include <unordered_map>
#include <thread>
#include <mutex>
#include <condition_variable>
#include <deque>
#include <atomic>
#include <algorithm>
#include <fcntl.h>
#include <io.h>
using namespace std; typedef long long ll; typedef unsigned long long ull; typedef __int128 LL;
static int M,N; static ll G,C,T; static const int MAXF=80;
static const ll P61=(1LL<<61)-1;
static ll rn[7],rd[7];
static vector<array<ll,4>> VT;
static const int MM=36;
struct Split{ char ty; int p,q; ull s,t; ll v; int pi; };           // ty: Z C R B P
struct PSplit{ ull J; vector<ull> g; };
static mutex pm; static vector<PSplit> ptab;
struct Node{ ull key=0; uint32_t parent=0xffffffffu; uint32_t first=0; uint8_t kind=0,nch=0; }; // kind 0 none 1 N 2 L
struct Ctx{ vector<Node> nd; };
static vector<Split> rootPath; static vector<int> rootSide;   // A lines
[[noreturn]] static void die(const string&s){ printf("FATAL %s\n",s.c_str()); fflush(stdout); exit(2);}
static ull pack(const Split&s){
  switch(s.ty){
    case 'Z': return 1ull|((ull)s.p<<3);
    case 'C': return 2ull|((ull)s.p<<3)|((ull)s.q<<6)|(s.s<<9)|(s.t<<15);
    case 'R': return 3ull|((ull)s.p<<3)|((ull)s.q<<6)|(s.s<<9)|(s.t<<15);
    case 'B': return 4ull|(s.s<<3)|((ull)s.v<<39);
    case 'P': return 5ull|((ull)s.pi<<3);
  } return 0;}
static Split unpack(ull k){ Split s; memset(&s,0,sizeof s); int t=k&7; k>>=3;
  if(t==1){s.ty='Z';s.p=(int)k;} else if(t==2||t==3){s.ty=t==2?'C':'R';s.p=k&7;s.q=(k>>3)&7;s.s=(k>>6)&63;s.t=(k>>12)&63;}
  else if(t==4){s.ty='B';s.s=k&((1ull<<36)-1);s.v=(ll)(k>>36);} else if(t==5){s.ty='P';s.pi=(int)k;} else s.ty='?'; return s;}
static bool num(const char*&p,ll&v){ while(*p==' ')p++; bool neg=false; if(*p=='-'){neg=true;p++;} if(*p<'0'||*p>'9')return false; v=0; int d=0; while(*p>='0'&&*p<='9'){v=v*10+(*p-'0');p++; if(++d>17)return false;} if(neg)v=-v; return true;}
static ull colmask(ull J){ ull m=0; for(int i=0;i<M;i++)for(int j=0;j<M;j++) if(J>>j&1) m|=1ull<<(i*M+j); return m;}
static ull rowmask(int i){ return ((1ull<<M)-1)<<(i*M);}
static bool partition(ull J,const vector<ull>&g){ ull u=0; for(ull x:g){ if(u&x) return false; u|=x;} return u==colmask(J); }
// parses split text up to end; returns number of children, 0 = bad
static int parseSplit(const char*p,Split&s){
  memset(&s,0,sizeof s); while(*p==' ')p++; s.ty=*p++; ll a,b,c,d,e;
  auto fin=[&](){ while(*p==' ')p++; return *p==0;};
  if(s.ty=='Z'){ if(!num(p,a)||!num(p,e)||e!=0||!fin()||a<0||a>=N) return 0; s.p=(int)a; return 2; }
  if(s.ty=='C'||s.ty=='R'){ if(!num(p,a)||!num(p,b)||!num(p,c)||!num(p,d)||!num(p,e)||e!=0||!fin())return 0;
    if(a<0||a>=M||b<0||b>=M||a==b||c<0||c>=(1<<M)||d<0||d>=(1<<M))return 0; s.p=(int)a;s.q=(int)b;s.s=c;s.t=d;return 2;}
  if(s.ty=='B'){ if(!num(p,a)||!num(p,e)||e!=0||!num(p,b)||!fin()||a<=0||a>=(1ll<<N)||b<0||b>=(1<<24))return 0; s.s=a;s.v=b;return 2;}
  if(s.ty=='P'){ vector<ll> v; while(num(p,a))v.push_back(a); if(!fin()||v.size()<3||v.back()!=0)return 0;
    PSplit ps; ps.J=v[0]; if(v[0]<=0||v[0]>=(1<<M)||!(v[0]&1))return 0; int n=__builtin_popcountll(ps.J); if((int)v.size()!=n+2)return 0;
    for(int i=1;i<=n;i++){ if(v[i]<0||v[i]>=(1ll<<N))return 0; ps.g.push_back(v[i]);} if(!partition(ps.J,ps.g))return 0;
    lock_guard<mutex> l(pm); s.pi=(int)ptab.size(); ptab.push_back(ps); return n; }
  return 0; }
struct Fact{ ll a[MM]; ll a0; double sc; };
struct PathItem{ Split s; int side; };
struct Branch{ vector<PathItem> it; ull zero,pos; };
struct Work{ // per thread
  double A[MM][MAXF+1]; ll B[MM][MAXF+1]; };
struct Stat{ ll fin=0,ok=0,fail=0,tight=0,ikind=0,viaMod=0,badfact=0,ebound=0,noexplicit=0; };
static void closure(Branch&b){ b.zero=b.pos=0; for(auto&x:b.it) if(x.s.ty=='Z'){ if(x.side==0)b.zero|=1ull<<x.s.p; else b.pos|=1ull<<x.s.p; }
  auto z=[&](int i,int j){return (b.zero>>(i*M+j))&1;}; bool ch=true;
  while(ch){ ch=false; auto set=[&](int i,int j){ if(!z(i,j)){b.zero|=1ull<<(i*M+j);ch=true;} };
    for(int i=1;i<=M-2;i++){ if(z(i,0))set(i+1,0); }
    for(int j=1;j<=M-2;j++){ if(z(1,j))set(1,j+1); }
    for(int i=1;i<=M-2;i++)for(int k=1;k<i;k++){ bool o=true; for(int h=0;h<k;h++) o=o&&z(i,h)&&z(i+1,h); if(o&&z(i,k))set(i+1,k);}
    for(int k=2;k<=M-1;k++)for(int j=k;j<=M-2;j++){ bool o=true; for(int h=1;h<k;h++) o=o&&z(h,j)&&z(h,j+1); if(o&&z(k,j))set(k,j+1);}
  } }
static inline void addm(Fact&f,ull m,ll k){ while(m){int c=__builtin_ctzll(m); f.a[c]+=k; m&=m-1;} }
static inline void addcol(Fact&f,int j,ll k){ for(int i=0;i<M;i++)f.a[i*M+j]+=k; }
static inline void addrow(Fact&f,int i,ll k){ for(int j=0;j<M;j++)f.a[i*M+j]+=k; }
// 1 ok, 0 invalid, 2 = valid provided E bounds hold (not provable by simple means)
static int parseFact(const char*p,const Branch&b,Fact&f,bool&isw,int&wc,string*why){
  memset(f.a,0,sizeof f.a); f.a0=0; f.sc=1; isw=false; while(*p==' ')p++; char ty=*p++; vector<ll> v; ll x; while(num(p,x))v.push_back(x); while(*p==' ')p++; if(*p)return 0;
  size_t n=v.size(); auto rg=[&](ll a,ll lo,ll hi){return a>=lo&&a<=hi;};
  switch(ty){
  case 'w': if(n!=1||!rg(v[0],0,N-1))return 0; isw=true;wc=(int)v[0]; f.a[wc]=1; return 1;
  case 'U': if(n!=1||!rg(v[0],0,M-1))return 0; f.a0=C; addrow(f,v[0],-1); return 1;
  case 'S': if(n!=2)return 0;
    if(v[0]==2&&rg(v[1],1,M-1)){ addrow(f,v[1],1);addrow(f,0,-1);return 1;}
    if(v[0]==3&&rg(v[1],1,M-1)){ addcol(f,0,1);addcol(f,v[1],-1);return 1;}
    if(v[0]==4&&rg(v[1],1,M-2)){ f.a[v[1]*M]=1; f.a[(v[1]+1)*M]=-1;return 1;}
    if(v[0]==5&&rg(v[1],1,M-2)){ f.a[M+v[1]]=1; f.a[M+v[1]+1]=-1;return 1;} return 0;
  case 'K': if(n!=2||!rg(v[0],0,M-1)||!rg(v[1],1,M-1))return 0; addcol(f,v[1],1); f.a[v[0]*M]-=1; return 1;
  case 'V': { if(n!=1||!rg(v[0],0,(ll)VT.size()-1))return 0; auto&t=VT[v[0]]; f.a0=t[0]*C; addcol(f,0,-t[1]); addrow(f,0,-t[2]); for(int i=0;i<M;i++)addrow(f,i,-t[3]); f.sc=1.0/t[1]; return 1; }
  case 'D': { if(n!=2||!rg(v[0],1,(1<<M)-1)||!rg(v[1],1,(1<<M)-1)||!(v[0]&1))return 0; int k=__builtin_popcountll(v[0]); if(k>=M||__builtin_popcountll(v[1])!=M-k+1)return 0;
    if(rn[k]*C>T*rd[k])return 0; for(int i=0;i<M;i++)for(int j=0;j<M;j++)if((v[1]>>i&1)&&(v[0]>>j&1))f.a[i*M+j]+=rn[k]; addcol(f,0,-rd[k]); f.sc=1.0/rd[k]; return 1;}
  case 'C': case 'R': { if(n!=5||!rg(v[4],0,1))return 0; bool found=false; for(auto&q:b.it) if(q.s.ty==ty&&q.side==v[4]&&q.s.p==v[0]&&q.s.q==v[1]&&(ll)q.s.s==v[2]&&(ll)q.s.t==v[3]){found=true;break;}
    if(!found){ if(why)*why="not on path"; return 0;}
    ll sg=v[4]?1:-1; int p1=(int)v[0],q1=(int)v[1];
    for(int i=0;i<M;i++){ if(v[2]>>i&1) f.a[ty=='C'?i*M+p1:p1*M+i]+=sg; if(v[3]>>i&1) f.a[ty=='C'?i*M+q1:q1*M+i]-=sg; }
    if(v[4]){ if(ty=='C'){addcol(f,p1,-1);addcol(f,q1,1);} else {addrow(f,p1,-1);addrow(f,q1,1);} } return 1; }
  case 'B': { if(n!=3||!rg(v[1],0,1))return 0; for(auto&q:b.it) if(q.s.ty=='B'&&q.side==v[1]&&(ll)q.s.s==v[0]&&q.s.v==v[2]){ ll sg=v[1]?1:-1; addm(f,v[0],sg); f.a0=-sg*v[2]; return 1;} if(why)*why="not on path"; return 0; }
  case 'Z': if(n!=2||v[1]!=0||!rg(v[0],0,N-1))return 0; if(!(b.zero>>v[0]&1)){ if(why)*why="not known zero"; return 0;} f.a[v[0]]=-1; return 1;
  case 'W': { if(n!=3||!rg(v[0],0,N-1)||!rg(v[1],0,1)||!rg(v[2],0,M-1))return 0; if(!(b.pos>>v[0]&1)){ if(why)*why="cell not known positive"; return 0;}
    int i=v[0]/M,j=v[0]%M; f.a[v[0]]+=1; if(v[1]==0){ if(j==v[2])return 0; addcol(f,j,-1);addcol(f,v[2],1);} else { if(i==v[2])return 0; addrow(f,i,-1);addrow(f,v[2],1);} return 1;}
  case 'T': { if(n!=3)return 0; int a=v[1],k=v[2]; auto z=[&](int i,int j){return (b.zero>>(i*M+j))&1;};
    if(v[0]==0){ if(k<1||a<=k||a>M-2)return 0; for(int h=0;h<k;h++) if(!z(a,h)||!z(a+1,h)){ if(why)*why="ties not known zero";return 0;} f.a[a*M+k]=1;f.a[(a+1)*M+k]=-1;return 1;}
    if(v[0]==1){ if(k<2||k>M-1||a<k||a>M-2)return 0; for(int h=1;h<k;h++) if(!z(h,a)||!z(h,a+1)){ if(why)*why="ties not known zero";return 0;} f.a[k*M+a]=1;f.a[k*M+a+1]=-1;return 1;} return 0;}
  case 'P': { if(n<3||!rg(v[0],1,(1<<M)-1)||!(v[0]&1))return 0; int k=__builtin_popcountll(v[0]); if((int)n!=k+2)return 0; ll sd=v[n-1]; if(!rg(sd,0,k-1))return 0; bool found=false;
    for(auto&q:b.it) if(q.s.ty=='P'&&q.side==sd){ PSplit ps; {lock_guard<mutex> l(pm); ps=ptab[q.s.pi];} if((ll)ps.J!=v[0])continue; bool e=true; for(int i=0;i<k;i++) e=e&&(ll)ps.g[i]==v[i+1]; if(e){found=true;break;} }
    if(!found){ if(why)*why="not on path"; return 0;}
    if(k==M){ addm(f,v[sd+1],1); f.a0=-C; } else { addm(f,v[sd+1],rn[k]); addcol(f,0,-rd[k]); f.sc=1.0/rd[k]; } return 1; }
  case 'E': { if(n<2||!rg(v[0],1,(1<<M)-1))return 0; int k=__builtin_popcountll(v[0]); if((int)n!=1+k+3*k)return 0; vector<ull> g; bool sure=true; int ti=1;
    for(int j=0;j<M;j++) if(v[0]>>j&1){ ll t=v[ti++]; if(!rg(t,0,1<<24))return 0; addcol(f,j,-2*t); f.a0+=t*t; }
    for(int i=0;i<k;i++){ ll m=v[1+k+3*i],lo=v[2+k+3*i],hi=v[3+k+3*i]; if(!rg(m,0,(1ll<<N)-1)||!rg(lo,0,1<<24)||!rg(hi,lo,1<<24))return 0; g.push_back(m); addm(f,m,lo+hi); f.a0-=lo*hi;
      bool lk=lo<=0,hk=false; for(int r=0;r<M;r++) if(((ull)m&~rowmask(r))==0&&hi>=C)hk=true;
      for(auto&q:b.it) if(q.s.ty=='B'){ if(q.side==1&&(q.s.s&~(ull)m)==0&&q.s.v>=lo)lk=true; if(q.side==0&&((ull)m&~q.s.s)==0&&q.s.v<=hi)hk=true; }
      // R_r >= R_0 (S 2): a lower bound on (part of) row 0 bounds every group that contains a whole row; an upper bound on any whole row bounds parts of row 0
      if(!lk) for(int r=0;r<M&&!lk;r++) if((rowmask(r)&~(ull)m)==0) for(auto&q:b.it) if(q.s.ty=='B'&&q.side==1&&(q.s.s&~rowmask(0))==0&&q.s.v>=lo)lk=true;
      if(!hk&&((ull)m&~rowmask(0))==0) for(auto&q:b.it) if(q.s.ty=='B'&&q.side==0&&q.s.v<=hi) for(int r=0;r<M;r++) if((rowmask(r)&~q.s.s)==0)hk=true;
      if(!lk||!hk){ sure=false; if(why)*why="E bound"; } }
    if(!partition(v[0],g))return 0; f.sc=1.0/C; return sure?1:2; }
  } return 0; }
static inline ull mulm(ull a,ull b){ unsigned __int128 t=(unsigned __int128)a*b; ull r=(ull)(t&P61)+(ull)(t>>61); if(r>=(ull)P61)r-=P61; return r;}
static ull powm(ull a,ull e){ull r=1;while(e){if(e&1)r=mulm(r,a);a=mulm(a,a);e>>=1;}return r;}
static inline ull tom(ll x){ x%=P61; if(x<0)x+=P61; return (ull)x;}
static bool ratrec(ull a,ll&nu,ll&de){ // |nu|,de <= 2^30
  const ll B=1ll<<30; ll r0=P61,r1=(ll)a,s0=0,s1=1; while(r1>B){ ll q=r0/r1; ll t=r0-q*r1;r0=r1;r1=t; t=s0-q*s1;s0=s1;s1=t; } if(s1==0||llabs(s1)>B)return false; nu=r1;de=s1; if(de<0){de=-de;nu=-nu;} return true;}
// target t (t.a W + t.a0). want sum lam f + t = -(s.W) - delta, s>=0.
// returns 0 fail, 1 closes with margin, 2 closes with delta==0 exactly. strictTarget: delta>=0 suffices
static int exactCheck(const vector<Fact>&F,const Fact&t,const vector<LL>&lam,LL D,bool strictTarget){
  LL d0=-D*(LL)t.a0; LL pen=0; for(size_t i=0;i<F.size();i++) d0-=lam[i]*(LL)F[i].a0;
  for(int c=0;c<N;c++){ LL s=D*(LL)t.a[c]; for(size_t i=0;i<F.size();i++) if(F[i].a[c]) s+=lam[i]*(LL)F[i].a[c]; if(s>0) pen+=s; } // s*W_c <= s*C
  if(pen> ((LL)1<<105)) return 0; LL dl=d0-pen*(LL)C; if(dl>0)return 1; if(dl==0&&strictTarget)return 2; return 0; }
static int closeCase(Work&w,const vector<Fact>&F,ull wset,const Fact&t,bool strictT,Stat&st){
  int n=(int)F.size(); int cells[MM],m=0; for(int c=0;c<N;c++) if(!(wset>>c&1))cells[m++]=c;
  for(int r=0;r<m;r++){ for(int i=0;i<n;i++)w.A[r][i]=F[i].a[cells[r]]*F[i].sc; w.A[r][n]=-t.a[cells[r]]*t.sc; }
  int prow[MAXF]; int row=0; int pr[MAXF];
  for(int i=0;i<n;i++){ prow[i]=-1; int b=-1;double bv=1e-9; for(int r=row;r<m;r++) if(fabs(w.A[r][i])>bv){bv=fabs(w.A[r][i]);b=r;} if(b<0)continue;
    if(b!=row)for(int k=i;k<=n;k++)swap(w.A[b][k],w.A[row][k]);
    double iv=1/w.A[row][i]; for(int r=row+1;r<m;r++) if(w.A[r][i]!=0){ double q=w.A[r][i]*iv; w.A[r][i]=0; for(int k=i+1;k<=n;k++)w.A[r][k]-=q*w.A[row][k]; } prow[i]=row++; }
  double x[MAXF]; for(int i=n-1;i>=0;i--){ if(prow[i]<0){x[i]=0;continue;} double s=w.A[prow[i]][n]; for(int k=i+1;k<n;k++)s-=w.A[prow[i]][k]*x[k]; x[i]=s/w.A[prow[i]][i]; }
  bool okl=true; vector<LL> lam(n); const double D=1152921504606846976.0; // 2^60
  for(int i=0;i<n;i++){ double l=x[i]*F[i].sc/t.sc; if(l<0){ if(x[i]<-1e-7)okl=false; l=0;} if(l>1000)okl=false; if(okl)lam[i]=(LL)(l*D); }
  if(!okl)return 0;
  int r=exactCheck(F,t,lam,(LL)1<<60,strictT); if(r)return r;
  // exact modular solve, same facts
  st.viaMod++;
  for(int r2=0;r2<m;r2++){ for(int i=0;i<n;i++)w.B[r2][i]=(ll)tom(F[i].a[cells[r2]]); w.B[r2][n]=(ll)tom(-t.a[cells[r2]]); }
  row=0; for(int i=0;i<n;i++){ pr[i]=-1; int b=-1; for(int q=row;q<m;q++) if(w.B[q][i]){b=q;break;} if(b<0)continue; if(b!=row)for(int k=i;k<=n;k++)swap(w.B[b][k],w.B[row][k]);
    ull iv=powm((ull)w.B[row][i],P61-2); for(int k=i;k<=n;k++)w.B[row][k]=(ll)mulm((ull)w.B[row][k],iv);
    for(int q=row+1;q<m;q++) if(w.B[q][i]){ ull f=(ull)w.B[q][i]; for(int k=i;k<=n;k++){ ll v=w.B[q][k]-(ll)mulm(f,(ull)w.B[row][k]); if(v<0)v+=P61; w.B[q][k]=v; } } pr[i]=row++; }
  ull y[MAXF]; ll nu[MAXF],de[MAXF]; LL L=1; for(int i=n-1;i>=0;i--){ if(pr[i]<0){y[i]=0;} else { ll s=w.B[pr[i]][n]; for(int k=i+1;k<n;k++) if(y[k]){ s-=(ll)mulm((ull)w.B[pr[i]][k],y[k]); if(s<0)s+=P61; } y[i]=(ull)s; }
    if(!ratrec(y[i],nu[i],de[i]))return 0; if(nu[i]<0)return 0; ll g=__gcd((ll)(L%de[i]),de[i]); L*=de[i]/g; if(L>((LL)1<<60))return 0; }
  for(int i=0;i<n;i++){ lam[i]=L/de[i]*nu[i]; if(lam[i]>((LL)1<<70))return 0; }
  return exactCheck(F,t,lam,L,strictT); }
static vector<string> splitBar(const char*b,const char*e){ vector<string> r; const char*s=b; for(const char*p=b;;p++){ if(p==e||*p=='|'){ const char*x=s,*y=p; while(x<y&&*x==' ')x++; while(y>x&&(y[-1]==' '||y[-1]=='\r'))y--; r.emplace_back(x,y); s=p+1; if(p==e)break; } } return r; }
static FILE*fout; static mutex fm;
static void dump(const char*tag,const string&where,const string&line,const Branch&b,const string&why){ lock_guard<mutex> l(fm);
  fprintf(fout,"%s\t%s\t%s\t%s\t",tag,where.c_str(),why.c_str(),line.c_str());
  for(auto&q:b.it){ if(q.s.ty=='Z')fprintf(fout,"Z %d %d;",q.s.p,q.side); else if(q.s.ty=='B')fprintf(fout,"B %llu %d %lld;",q.s.s,q.side,q.s.v); else if(q.s.ty=='P'){ auto&ps=ptab[q.s.pi]; fprintf(fout,"P %llu",ps.J); for(ull g:ps.g)fprintf(fout," %llu",g); fprintf(fout," %d;",q.side);} else fprintf(fout,"%c %d %d %llu %llu %d;",q.s.ty,q.s.p,q.s.q,q.s.s,q.s.t,q.side);} fprintf(fout,"\n"); }
// line = after "L id "
static void doCase(Work&w,const char*b,const char*e,const Branch&br,const string&where,Stat&st){
  st.fin++; vector<string> f=splitBar(b,e); string raw(b,e); if(!raw.empty()&&raw.back()=='\r')raw.pop_back();
  if(f.size()<2||(f[0]!="O"&&f[0]!="I")){ st.fail++; dump("BADLINE",where,raw,br,""); return; }
  Fact t; bool strictT; string why; int warn=0; bool isw;int wc;
  if(f[0]=="O"){ if(f[1]!="-"){st.fail++;dump("BADLINE",where,raw,br,"extra");return;} memset(t.a,0,sizeof t.a); addcol(t,0,1); t.a0=-T; t.sc=1; strictT=true; }
  else { st.ikind++; strictT=false; int r=parseFact(f[1].c_str(),br,t,isw,wc,&why); if(!r){st.fail++;st.badfact++;dump("BADEXTRA",where,raw,br,why);return;} if(r==2)warn=1; }
  vector<Fact> F; F.reserve(f.size()); ull ws=0; Fact x;
  for(size_t i=2;i<f.size();i++){ if(f[i].empty())continue; int r=parseFact(f[i].c_str(),br,x,isw,wc,&why); if(!r){ st.fail++;st.badfact++; dump("BADFACT",where,raw,br,f[i]+" : "+why); return; } if(r==2)warn=1; if(isw)ws|=1ull<<wc; else F.push_back(x); }
  if((int)F.size()>MAXF-1){st.fail++;dump("TOOMANY",where,raw,br,"");return;}
  int r=closeCase(w,F,ws,t,strictT,st);
  if(!r){ st.fail++; dump("OPEN",where,raw,br,warn?"+EBOUND":""); return; }
  if(warn){ st.fail++; st.ebound++; dump("EBOUND",where,raw,br,""); return; }
  st.ok++; if(r==2)st.tight++; }
struct Reader{ FILE*f; bool pipe; string carry; bool eof=false;
  Reader(const string&fn){ size_t n=fn.size(); pipe=n>3&&fn.substr(n-3)==".xz"; f=pipe?_popen(("xz -dc -T1 \""+fn+"\"").c_str(),"rb"):fopen(fn.c_str(),"rb"); if(!f)die("open "+fn); }
  bool next(string&out){ if(eof)return false; const size_t B=1<<22; out=carry; size_t o=out.size(); out.resize(o+B); size_t g=fread(&out[o],1,B,f); out.resize(o+g); carry.clear(); if(g<B){ if(!feof(f)){die("read error");} eof=true; if(!out.empty()&&out.back()!='\n')out+='\n'; return !out.empty(); } size_t p=out.rfind('\n'); if(p==string::npos)die("no newline"); carry=out.substr(p+1); out.resize(p+1); return true; }
  void close(){ int r=pipe?_pclose(f):fclose(f); if(r)die("decompressor/close status"); } };
static bool header(const string&l){ char z[8]; ll a[5]; if(sscanf(l.c_str(),"%7s %lld %lld %lld %lld %lld",z,a,a+1,a+2,a+3,a+4)!=6||strcmp(z,"H"))return false; M=a[0];G=a[1];C=a[2];T=a[3]; N=M*M; return M>=3&&M<=6&&a[4]==1; }
static void setup(const char*over){
  rn[1]=1;rd[1]=1;rn[2]=1;rd[2]=1;rn[3]=13;rd[3]=12;rn[4]=10;rd[4]=9;rn[5]=9;rd[5]=8;rn[6]=17;rd[6]=15;
  if(C<=0||T*rd[M]!=C*rn[M])die("header ratio is not the claimed one"); if(C>=(1<<21))die("C too large for overflow bounds");
  if(over){ T=atoll(over); printf("NEGATIVE CONTROL: T overridden to %lld\n",T);}
  static const vector<vector<array<ll,4>>> V={{{4,3,1,0},{6,3,0,1}},{{3,2,1,0},{12,4,0,2},{1101,1000,633,-133}},{{8,5,3,0},{20,5,0,3},{76,50,31,-1},{49,50,49,-10},{31,50,76,-19}},{{35,18,11,1},{30,6,0,4},{13094,10000,9268,-1029},{9261,10000,13103,-2307},{6125,10000,19375,-3875}}}; VT=V[M-3];
}
static ll nSplit=0; static ll structErr=0;
static void addNode(vector<Node>&nd,const char*p,const string&where){ // p after "N "
  ll id,first; if(!num(p,id)||!num(p,first)||id<0||first<=0||id>=4000000000ll||first>=4000000000ll)die("bad N line "+where); Split s; int k=parseSplit(p,s); if(!k)die(string("bad split: ")+p+" "+where);
  size_t need=(size_t)max(id,first+k-1)+1; if(nd.size()<need){ if(nd.capacity()<need)nd.reserve(max(need,nd.capacity()*3/2)); nd.resize(need);} if(nd[id].kind){structErr++;printf("STRUCT duplicate node %lld %s\n",id,where.c_str());return;}
  nd[id].kind=1; nd[id].key=pack(s); nd[id].first=(uint32_t)first; nd[id].nch=k; nSplit++;
  for(int i=0;i<k;i++){ if(first+i==0||nd[first+i].parent!=0xffffffffu){structErr++;printf("STRUCT child %lld has two parents %s\n",first+i,where.c_str());} else nd[first+i].parent=(uint32_t)id; } }
static bool pathOf(const vector<Node>&nd,ll id,vector<PathItem>&it){ int g=0; while(id!=0){ if((size_t)id>=nd.size()||nd[id].parent==0xffffffffu||++g>4000)return false; const Node&p=nd[nd[id].parent]; it.push_back({unpack(p.key),(int)(id-p.first)}); id=nd[id].parent; } return true; }
// reachability from root, every reachable node defined exactly once
static void traverse(const vector<Node>&nd,ll&N1,ll&L1,ll&undef,ll&unreach){ N1=L1=undef=0; vector<uint32_t> st{0}; while(!st.empty()){ uint32_t v=st.back(); st.pop_back(); const Node&x=nd[v]; if(x.kind==1){N1++; for(int i=0;i<x.nch;i++)st.push_back(x.first+i);} else if(x.kind==2)L1++; else { undef++; if(undef<10)printf("STRUCT undefined node %u\n",v);} }
  unreach=0; for(auto&x:nd) if(x.kind)unreach++; unreach-=N1+L1; }
int main(int argc,char**argv){
  if(argc<5)return 1; string fn=argv[1],pf=argv[2],op=argv[3]; int W=atoi(argv[4]); fout=fopen((op+".open").c_str(),"wb"); if(!fout)die("out");
  vector<Node> nd; bool gotH=false; ll lines=0;
  { Reader r(fn); string s; while(r.next(s)){ char*p=&s[0],*e=p+s.size(); while(p<e){ char*q=(char*)memchr(p,'\n',e-p); *q=0; if(q>p&&q[-1]=='\r')q[-1]=0; lines++;
      if(*p=='L'){} else if(*p=='N'&&p[1]==' '){ if(!gotH)die("N before H"); addNode(nd,p+2,"main"); }
      else if(*p=='H'){ if(gotH)die("two headers"); if(!header(p))die("bad header"); gotH=true; setup(argc>5?argv[5]:nullptr); }
      else if(*p=='A'){ int c,v; char z[4]; if(sscanf(p,"A %3s %d %d",z,&c,&v)!=3||strcmp(z,"Z")||c<0||c>=N||(v!=0&&v!=1))die("bad A"); Split sp; memset(&sp,0,sizeof sp); sp.ty='Z';sp.p=c; rootPath.push_back(sp);rootSide.push_back(v); }
      else if(*p==0){} else die(string("unknown line ")+p); p=q+1; } } r.close(); }
  if(nd.empty())nd.resize(1);
  printf("file %s M=%d C=%lld T=%lld region:",fn.c_str(),M,C,T); for(size_t i=0;i<rootPath.size();i++)printf(" %d:%d",rootPath[i].p,rootSide[i]); printf("\nnodes N=%lld lines=%lld\n",nSplit,lines); fflush(stdout);
  // patch
  unordered_map<ll,string> rep; unordered_map<ll,vector<string>> sub; ll dupRep=0,bothRep=0;
  if(pf!="-"){ Reader r(pf); string s; ll cur=-1; while(r.next(s)){ size_t p=0; while(p<s.size()){ size_t q=s.find('\n',p); string l=s.substr(p,q-p); p=q+1; if(!l.empty()&&l.back()=='\r')l.pop_back(); if(l.empty())continue; const char*z=l.c_str()+1; ll id;
      if(l[0]=='S'){ if(!num(z,id))die("bad S"); cur=id; if(sub.count(id))die("dup S"); sub[id]; } else if(cur>=0) sub[cur].push_back(l); else if(l[0]=='L'){ if(!num(z,id))die("bad patch L"); if(rep.count(id)){dupRep++;} rep[id]=string(z); } else die("bad patch line"); } } r.close(); }
  for(auto&x:sub) if(rep.count(x.first))bothRep++;
  printf("patch: %zu replaced, %zu subtrees, dup %lld both %lld\n",rep.size(),sub.size(),dupRep,bothRep);
  // second pass
  deque<string> qu; mutex qm; condition_variable cv,cv2; bool done=false; vector<Stat> ss(W); atomic<ll> repUsed{0},subUsed{0},subN{0},subErr{0},noPath{0},dupL{0},origFin{0};
  auto mk=[&](Branch&b,const vector<Node>&n2,ll id)->bool{ b.it.clear(); for(size_t i=0;i<rootPath.size();i++)b.it.push_back({rootPath[i],rootSide[i]}); return pathOf(n2,id,b.it); };
  auto worker=[&](int k){ Work*w=new Work; Stat st; Branch br; string s;
    while(true){ { unique_lock<mutex> l(qm); cv.wait(l,[&]{return !qu.empty()||done;}); if(qu.empty())break; s=move(qu.front()); qu.pop_front(); cv2.notify_one(); }
      const char*p=s.data(),*e=p+s.size(); while(p<e){ const char*q=(const char*)memchr(p,'\n',e-p); if(*p=='L'){ const char*z=p+1; ll id; if(!num(z,id)||(size_t)id>=nd.size())die("bad L id (or parentless)");
          uint8_t old=__atomic_exchange_n(&nd[id].kind,(uint8_t)2,__ATOMIC_RELAXED); if(old!=0){ dupL++; if(old==1)die("id both N and L"); }
          origFin++; if(!mk(br,nd,id)){ noPath++; dump("NOPATH",to_string(id),string(p,q),br,""); p=q+1; continue; } closure(br);
          auto is=sub.find(id); if(is!=sub.end()){ subUsed++; vector<Node> n2; for(auto&l:is->second) if(l[0]=='N'){ static mutex am; lock_guard<mutex> g(am); addNode(n2,l.c_str()+1,"sub "+to_string(id)); subN++; }
            vector<PathItem> base=br.it; if(n2.empty())n2.resize(1);
            for(auto&l:is->second) if(l[0]=='L'){ const char*y=l.c_str()+1; ll j; if(!num(y,j)||(size_t)j>=n2.size()){subErr++;continue;} if(n2[j].kind){subErr++;continue;} n2[j].kind=2; Branch b2; b2.it=base; if(!pathOf(n2,j,b2.it)){subErr++;continue;} closure(b2); doCase(*w,y,l.c_str()+l.size(),b2,to_string(id)+"/"+to_string(j),st); } else if(l[0]!='N')subErr++;
            ll a,b,u,x; traverse(n2,a,b,u,x); if(u||x)subErr++; }
          else { auto ir=rep.find(id); if(ir!=rep.end()){ repUsed++; const char*y=ir->second.c_str(); ll j; num(y,j); doCase(*w,y,ir->second.c_str()+ir->second.size(),br,to_string(id),st); } else doCase(*w,z,q,br,to_string(id),st); } }
        p=q+1; } } ss[k]=st; delete w; };
  vector<thread> th; for(int i=0;i<W;i++)th.emplace_back(worker,i);
  { Reader r(fn); string s; while(r.next(s)){ unique_lock<mutex> l(qm); cv2.wait(l,[&]{return qu.size()<(size_t)W*2;}); qu.push_back(move(s)); cv.notify_one(); } r.close(); }
  { lock_guard<mutex> l(qm); done=true; } cv.notify_all(); for(auto&t:th)t.join();
  Stat a; for(auto&x:ss){a.fin+=x.fin;a.ok+=x.ok;a.fail+=x.fail;a.tight+=x.tight;a.ikind+=x.ikind;a.viaMod+=x.viaMod;a.badfact+=x.badfact;a.ebound+=x.ebound;}
  ll n1,l1,u,x; traverse(nd,n1,l1,u,x); structErr+=u+dupL;
  printf("tree: reachable splits=%lld finals=%lld undefined=%lld unreachable=%lld dupL=%lld nopath=%lld structErr=%lld\n",n1,l1,u,x,(ll)dupL,(ll)noPath,structErr);
  printf("patch used: %lld replaced, %lld subtrees (%lld splits, err %lld)\n",(ll)repUsed,(ll)subUsed,(ll)subN,(ll)subErr);
  printf("splits total=%lld final cases checked=%lld (orig file %lld) verified=%lld unverified=%lld [badfact=%lld ebound-only=%lld] tight=%lld kindI=%lld modular=%lld\n",nSplit,a.fin,(ll)origFin,a.ok,a.fail,a.badfact,a.ebound,a.tight,a.ikind,a.viaMod);
  bool good=!a.fail&&!structErr&&!noPath&&!subErr&&!x&&repUsed==(ll)rep.size()&&subUsed==(ll)sub.size()&&!dupRep&&!bothRep; printf("%s\n",good?"ALL VERIFIED":"NOT FULLY VERIFIED"); fclose(fout); return good?0:3; }
