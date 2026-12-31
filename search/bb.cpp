// Branch and bound for the four-machine L2-vs-makespan ratio.
// Variables w[i][j] >= 0: total size of jobs on machine i of a best-makespan schedule y (rows)
// and machine j of a squared-load minimiser x (columns). Rows sorted up with R3=1; columns sorted down, L0 = peak.
// Maximise L0. Every branch is a closed linear condition implied by optimality (see PROOF.md).
#include <bits/stdc++.h>
#include <atomic>
#include <thread>
#include <mutex>
#include <condition_variable>
using namespace std;
#ifndef MM
#define MM 4
#endif
constexpr int M=MM,N=M*M; // loads are in units where the best makespan is C; grid 1/G
constexpr double G=1024;
static double rg(double x){return round(x*G)/G;}
struct Con{ double g0; array<double,N> g; string d; };
struct Tab{ // basic = b + sum a*nonbasic ; z = z0 + sum c*nonbasic
  int nb[N]; double c[N]; double z0; vector<int> bas; vector<double> b; vector<array<double,N>> a; int pos[N]; // pos: >=0 basic row, <0 nonbasic -(j+1)
  int nid=N; vector<string> desc; vector<pair<double,array<double,N>>> org; int bad=-1;
  void init(int peak){ for(int j=0;j<N;j++){nb[j]=j;pos[j]=-(j+1);c[j]=(j%M==peak);} z0=0; }
  int addrow(const Con&g){ array<double,N> r{}; double r0=g.g0;
    for(int k=0;k<N;k++) if(g.g[k]!=0){ if(pos[k]<0) r[-pos[k]-1]+=g.g[k]; else{ r0+=g.g[k]*b[pos[k]]; auto&q=a[pos[k]]; for(int j=0;j<N;j++) r[j]+=g.g[k]*q[j]; } }
    bas.push_back(nid++); desc.push_back(g.d); org.push_back({g.g0,g.g}); b.push_back(r0); a.push_back(r); return b.size()-1; }
  void pivot(int i,int j){ auto&p=a[i]; double inv=1/p[j]; // basic_i = b + .. + p_j nb_j  => nb_j = (basic_i - b - ..)/p_j
    int out=bas[i],in=nb[j]; double pb=-b[i]*inv; array<double,N> r; for(int k=0;k<N;k++) r[k]=-p[k]*inv; r[j]=inv;
    for(size_t t=0;t<b.size();t++) if((int)t!=i){ double f=a[t][j]; if(f==0) continue; a[t][j]=0; b[t]+=f*pb; auto&q=a[t]; for(int k=0;k<N;k++) q[k]+=f*r[k]; }
    double f=c[j]; c[j]=0; z0+=f*pb; for(int k=0;k<N;k++) c[k]+=f*r[k];
    p=r; b[i]=pb; bas[i]=in; nb[j]=out; if(in<N) pos[in]=i; if(out<N) pos[out]=-(j+1); }
  bool primal(){ for(int it=0;it<500;it++){ int j=-1; double bc=1e-11; for(int k=0;k<N;k++) if(c[k]>bc){bc=c[k];j=k;} if(j<0) return true; int i=-1; double br=1e100; for(size_t t=0;t<b.size();t++) if(a[t][j]<-1e-11){ double q=-b[t]/a[t][j]; if(q<br){br=q;i=t;} } if(i<0) return false; pivot(i,j);} return false; }
  // 1 optimal, 0 infeasible, -1 trouble. stops early when z0 <= cut
  int dual(double cut){ for(int it=0;it<400;it++){ if(z0<=cut) return 1; int i=-1; double bb=-1e-10; if(it<200){ for(size_t t=0;t<b.size();t++) if(b[t]<bb){bb=b[t];i=t;} } else { int id=INT_MAX; for(size_t t=0;t<b.size();t++) if(b[t]<-1e-10&&bas[t]<id){id=bas[t];i=t;} }
      if(i<0) return 1; int j=-1; double br=1e100,ba=0; for(int k=0;k<N;k++) if(a[i][k]>1e-9){ double q=max(0.0,-c[k])/a[i][k]; if(q<br-1e-12||(q<br+1e-12&&a[i][k]>ba)){br=q;j=k;ba=a[i][k];} } if(j<0){bad=i;return 0;} pivot(i,j);} return -1; }
  // check a pruning decision against the original constraints (r=0 infeasible, r=1 bound<=cut)
  bool honest(int r,double cut)const{ double P[N],P0; const double*l; if(r==0){ P0=0; for(int k=0;k<N;k++)P[k]=0; int id=bas[bad]; if(id<N) P[id]=1; else { P0=org[id-N].first; for(int k=0;k<N;k++)P[k]=org[id-N].second[k]; } l=a[bad].data(); } else { P0=0; for(int k=0;k<N;k++) P[k]=(k%M==0); l=c; }
    double big=1; for(int j=0;j<N;j++){ double v=-l[j]; if(v<-1e-9) return false; if(nb[j]<N||v<=0) continue; auto&o=org[nb[j]-N]; big=max(big,v); P0+=v*o.first; for(int k=0;k<N;k++) P[k]+=v*o.second[k]; }
    for(int k=0;k<N;k++) if(P[k]>1e-8*big) return false; return r==0? P0<-1e-7*big : P0<=cut+1e-10*big; }
  bool primalfeas()const{ for(double x:b) if(x<-1e-7) return false; return true; }
  Tab rebuild()const{ Tab t; t.init(0); for(int i=0;i<(int)org.size();i++){ Con g; g.g0=org[i].first; g.g=org[i].second; g.d=desc[i]; t.addrow(g); if(i==M-1) t.primal(); } return t; }
  void sol(double*w)const{ for(int k=0;k<N;k++) w[k]=pos[k]<0?0:max(0.0,b[pos[k]]); }
};
struct Node{ Tab t; double lo[M],hi[M]; int depth; long long id=0; };
double T=10.0/9, EPS=1e-9; atomic<long long> nodes{0},leaves{0},trouble{0},spatial{0},noviol{0}; atomic<bool> stopf{false}; atomic<double> done{0}; static void adddone(double x){ double o=done; while(!done.compare_exchange_weak(o,o+x)); } mutex io; double bestfeas=0;
int KD=10; double AMAX=7.0/9;
static inline Con zero(){Con c;c.g0=0;c.g.fill(0);return c;}
static void addR(Con&c,int i,double f){for(int j=0;j<M;j++)c.g[i*M+j]+=f;}
static void addL(Con&c,int j,double f){for(int i=0;i<M;i++)c.g[i*M+j]+=f;}
double C=9, QT=1e-6; double LS[M]; // exact tangent point: peak T, the rest equal

string S(double x){ return to_string((long long)llround(x*G)); }
Con tang(const double*L,const Node&n){ Con c=zero(); c.d="Q"; for(int j=0;j<M;j++){ addL(c,j,-2*L[j]); c.g0+=L[j]*L[j]; c.d+=" "+S(L[j]); } for(int i=0;i<M;i++){ addR(c,i,n.lo[i]+n.hi[i]); c.g0-=n.lo[i]*n.hi[i]; c.d+=" "+S(n.lo[i])+" "+S(n.hi[i]); } return c; }
FILE*cert=nullptr; atomic<long long> nid{1};
void leafout(const Node&k,int r){ if(!cert) return; ostringstream o; o<<"L "<<k.id<<" "<<(r==0?"I":"O"); const Tab&t=k.t; 
  auto nm=[&](int id){ if(id<N) return "w "+to_string(id); return t.desc[id-N]; };
  if(r==0) o<<" | "<<nm(t.bas[t.bad]); else o<<" | -"; for(int j=0;j<N;j++) { double v=r==0?-t.a[t.bad][j]:-t.c[j]; if(v>1e-10) o<<" | "<<nm(t.nb[j]); } o<<"\n"; lock_guard<mutex> g(io); fputs(o.str().c_str(),cert); }
int settle(Node&n,double cut){ // dual simplex + lazy tangent cuts of  sum L^2 <= sum R^2
  auto solve=[&]{ int s=n.t.dual(cut); for(int tr=0;tr<2;tr++){ if(s==0? n.t.honest(0,cut) : s==1&&(n.t.z0>cut||n.t.honest(1,cut))) return s; if(tr==0){ n.t=n.t.rebuild(); s=n.t.dual(cut);} } trouble++; if(n.t.z0<=cut||s==0) n.t.z0=cut+1e-3*C; return 1; };
  int s=solve(); for(int r=0;r<12&&s==1&&n.t.z0>cut;r++){ double w[N]; n.t.sol(w); double L[M]={},R[M]={}; for(int i=0;i<M;i++)for(int j=0;j<M;j++){L[j]+=w[i*M+j];R[i]+=w[i*M+j];}
    double lhs=0,rhs=0; for(int j=0;j<M;j++) lhs+=L[j]*L[j]; for(int i=0;i<M;i++) rhs+=(n.lo[i]+n.hi[i])*R[i]-n.lo[i]*n.hi[i];
    if(lhs<=rhs+QT) break; for(int j=0;j<M;j++) L[j]=rg(L[j]); Con c=tang(L,n);
    n.t.addrow(c); s=solve(); } return s; }
double minsq(const double*w){ // exact min over assignments of nonzero bundles (small B&B)
  vector<double> v; double S=0; for(int k=0;k<N;k++) if(w[k]>1e-9){v.push_back(w[k]);S+=w[k];} sort(v.rbegin(),v.rend()); double best=1e9; double l[M]={}; long long cnt=0;
  function<void(size_t,double)> f=[&](size_t i,double rem){ if(++cnt>3000000) return; double q=0; for(double x:l)q+=x*x; // lower bound: water-fill ignored
    if(i==v.size()){best=min(best,q);return;} double s[M]; copy(l,l+M,s); sort(s,s+M); double r=rem,acc=0; double lb=0; {int k=1; double lev=s[0]; acc=s[0]; while(k<M){ if((s[k]*k-acc)>=r) break; acc+=s[k]; k++; } lev=(acc+r)/k; lb=k*lev*lev; for(int z=k;z<M;z++) lb+=s[z]*s[z]; } if(lb>=best-1e-12) return;
    for(int j=0;j<M;j++){ bool dup=false; for(int k=0;k<j;k++) if(fabs(l[k]-l[j])<1e-12) dup=true; if(dup) continue; l[j]+=v[i]; f(i+1,rem-v[i]); l[j]-=v[i]; } };
  f(0,S); return best; }
struct Cand{ double sc; Con c1,c2; int box; double at; };
// returns children (0 = pruned)
vector<Node> expand(Node&n){ vector<Node> out; nodes++; double cut=T+EPS; if(n.t.z0<=cut){leaves++; if(n.id==0) leafout(n,1); return out;}
  double w[N]; n.t.sol(w); double L[M]={},R[M]={}; for(int i=0;i<M;i++)for(int j=0;j<M;j++){L[j]+=w[i*M+j];R[i]+=w[i*M+j];}
  vector<Cand> cs;
  for(int side=0;side<2;side++) for(int p=0;p<M;p++) for(int q=0;q<M;q++) if(p!=q){ double gap=side?R[p]-R[q]:L[p]-L[q]; if(side? p<q : p>q) continue; if(gap<1e-6*C) continue; // p heavier
    constexpr int F=1<<M; double A[F],B[F]; for(int s=0;s<F;s++){A[s]=B[s]=0; for(int k=0;k<M;k++) if(s>>k&1){ A[s]+=side?w[p*M+k]:w[k*M+p]; B[s]+=side?w[q*M+k]:w[k*M+q]; } }
    for(int s=1;s<F;s++) for(int t=0;t<F;t++){ if(s==F-1&&t==F-1) continue; double d=A[s]-B[t]; double v=min(d,gap-d); if(v<1e-6*C) continue; 
      bool red=false; for(int k=0;k<M&&!red;k++){ if((s>>k&1)&&(side?w[p*M+k]:w[k*M+p])<1e-9) red=true; if((t>>k&1)&&(side?w[q*M+k]:w[k*M+q])<1e-9) red=true; } if(red) continue;
      Cand c; c.sc=v*(1+0.15*(2+M-__builtin_popcount(s)-__builtin_popcount(t))); c.box=-1; c.c1=zero(); c.c2=zero(); // c1: d<=0 ; c2: d>=gap
      for(int k=0;k<M;k++){ if(s>>k&1){int id=side?p*M+k:k*M+p; c.c1.g[id]-=1; c.c2.g[id]+=1;} if(t>>k&1){int id=side?q*M+k:k*M+q; c.c1.g[id]+=1; c.c2.g[id]-=1;} }
      if(side){addR(c.c2,p,-1);addR(c.c2,q,1);} else {addL(c.c2,p,-1);addL(c.c2,q,1);} {string q0=string(side?"R ":"C ")+to_string(p)+" "+to_string(q)+" "+to_string(s)+" "+to_string(t); c.c1.d=q0+" 0"; c.c2.d=q0+" 1";} cs.push_back(c); } }
  sort(cs.begin(),cs.end(),[](const Cand&a,const Cand&b){return a.sc>b.sc;}); if((int)cs.size()>KD) cs.resize(KD);
  { double qL=0,qR=0; for(int j=0;j<M;j++) qL+=L[j]*L[j]; for(int i=0;i<M;i++) qR+=R[i]*R[i]; if(qL>qR+QT||cs.empty()){ int bi=-1; double bg=1e-9; for(int i=0;i<M;i++){ double g=(R[i]-n.lo[i])*(n.hi[i]-R[i]); if(n.hi[i]-n.lo[i]<1.5/G) continue; if(g>bg){bg=g;bi=i;} } if(bi>=0){ Cand c; c.sc=0; c.box=bi; double mid=(n.lo[bi]+n.hi[bi])/2; c.at=rg(0.5*R[bi]+0.5*mid); if(c.at<=n.lo[bi]||c.at>=n.hi[bi]) c.at=rg(mid); cs.push_back(c);} } }
  if(cs.empty()){ noviol++; double q=0; for(double x:L) q+=x*x; double mq=minsq(w); lock_guard<mutex> g(io); if(noviol<6||mq>q-1e-7){ printf("no pairwise violation: X=%.6f Q=%.6f minQ=%.6f %s\n",n.t.z0,q,mq,mq>q-1e-7?"*** FEASIBLE ***":"(needs multiway move)"); for(int i=0;i<M;i++){for(int j=0;j<M;j++)printf(" %.4f",w[i*M+j]);puts("");} fflush(stdout);} return out; }
  if(getenv("DBG")&&n.depth>200&&n.depth%200<1){ lock_guard<mutex> g(io); printf("depth %d z0-T=%.3e cands %zu lastbox %d\n",n.depth,n.t.z0-T,cs.size(),cs.back().box); for(int i=0;i<M;i++){for(int j=0;j<M;j++)printf(" %.6f",w[i*M+j]);printf("   R %.6f box [%.6f %.6f]\n",R[i],n.lo[i],n.hi[i]);} printf("L"); for(double x:L)printf(" %.6f",x); puts(""); }
  double bs=-1; vector<Node> bc; vector<pair<Node,int>> bl; string bd; for(auto&c:cs){ vector<Node> ch; vector<pair<Node,int>> lf; double sc[2]; for(int s=0;s<2;s++){ Node k=n; k.depth++; if(c.box<0) k.t.addrow(s?c.c2:c.c1); else { Con g=zero(); if(s){ addR(g,c.box,1); g.g0=-c.at; k.lo[c.box]=c.at; } else { addR(g,c.box,-1); g.g0=c.at; k.hi[c.box]=c.at; } g.d=string("B ")+to_string(c.box)+" "+to_string(s)+" "+S(c.at); k.t.addrow(g); 
        double LL[M]; for(int j=0;j<M;j++) LL[j]=rg(L[j]); k.t.addrow(tang(LL,k)); k.t.addrow(tang(LS,k)); }
      int r=settle(k,cut); if(r<0) trouble++; if(r==0||(r==1&&k.t.z0<=cut)) { sc[s]=0.06*C; if(cert){k.depth=s; lf.push_back({k,r});} } else { sc[s]=min(0.04*C,max(0.0,n.t.z0-k.t.z0)); k.id=s; ch.push_back(move(k)); } }
    double sco=(sc[0]+1e-4)*(sc[1]+1e-4); if(sco>bs){bs=sco;bc=move(ch); bl=move(lf); bd=c.box<0?c.c1.d:string("B ")+to_string(c.box)+" 0 "+S(c.at); if(bc.empty()) break;} }
  if(bc.empty()) leaves++; adddone((2-(int)bc.size())*ldexp(1.0,-(n.depth+1)));
  if(cert){ long long a=nid.fetch_add(2); {ostringstream o; o<<"N "<<n.id<<" "<<a<<" "<<bd<<"\n"; lock_guard<mutex> g(io); fputs(o.str().c_str(),cert);} for(auto&x:bc) x.id+=a; for(auto&x:bl){ x.first.id=a+x.first.depth; leafout(x.first,x.second);} }
  return bc; }
int main(int argc,char**argv){ double tl=50; int th=8; if(argc>1) T=atof(argv[1]); if(argc>2) tl=atof(argv[2]); if(argc>3) th=atoi(argv[3]); if(argc>4) C=atof(argv[4]); double AL=0; AMAX=C; if(argc>5) AL=atof(argv[5]); if(argc>6) AMAX=atof(argv[6]); if(argc>7) KD=atoi(argv[7]); if(argc>8) cert=fopen(argv[8],"w"); EPS=1e-12*C; LS[0]=T; { double av=argc>9?atof(argv[9]):((M-1)*C+AMAX-T)/(M-1); for(int j=1;j<M;j++) LS[j]=rg(av); }
  Node r; r.depth=0; r.t.init(0); for(int i=0;i<M;i++){ r.lo[i]=0; r.lo[i]=AL; r.hi[i]=C; } r.lo[M-1]=C; r.hi[0]=AMAX; Con c;
  for(int i=0;i<M;i++){c=zero();addR(c,i,-1);c.g0=C;c.d="U "+to_string(i);r.t.addrow(c);} if(!r.t.primal()){puts("root fail");return 1;}
  for(int i=0;i+1<M;i++){c=zero();addR(c,i+1,1);addR(c,i,-1);c.d="SR "+to_string(i);r.t.addrow(c);} c=zero();addR(c,M-1,1);c.g0=-C;c.d="TOP";r.t.addrow(c); c=zero();addR(c,0,-1);c.g0=AMAX;c.d="AHI";r.t.addrow(c); c=zero();addR(c,0,1);c.g0=-AL;c.d="ALO";r.t.addrow(c);
  for(int j=0;j+1<M;j++){c=zero();addL(c,j,1);addL(c,j+1,-1);c.d="SC "+to_string(j);r.t.addrow(c);} r.t.addrow(tang(LS,r)); if(cert) fprintf(cert,"H %d %d %.17g %.17g %.17g %.17g\n",M,(int)G,C,T,AL,AMAX); int s=settle(r,T+EPS); printf("root %d bound %.6f target %.9f\n",s,r.t.z0,T);
  vector<Node> st; st.push_back(r); mutex mu; condition_variable cv; int busy=0; auto t0=chrono::steady_clock::now(); vector<thread> ts; atomic<int> maxd{0};
  for(int k=0;k<th;k++) ts.emplace_back([&]{ vector<Node> loc; while(true){ if(loc.empty()){ unique_lock<mutex> g(mu); cv.wait(g,[&]{return !st.empty()||busy==0||stopf;}); if(stopf||(st.empty()&&busy==0)){cv.notify_all();return;} loc.push_back(move(st.back())); st.pop_back(); busy++; }
      while(!loc.empty()&&!stopf){ Node n=move(loc.back()); loc.pop_back(); if(n.depth>maxd) maxd=n.depth; auto ch=expand(n); for(auto&x:ch) loc.push_back(move(x)); if(loc.size()>1){ unique_lock<mutex> g(mu); if((int)st.size()<th){ st.push_back(move(loc.front())); loc.erase(loc.begin()); cv.notify_one(); } } }
      { unique_lock<mutex> g(mu); if(stopf) for(auto&x:loc) st.push_back(move(x)); loc.clear(); busy--; if(busy==0) cv.notify_all(); } } });
  thread wd([&]{ while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<tl){ this_thread::sleep_for(chrono::milliseconds(50)); { lock_guard<mutex> g(mu); if(busy==0&&st.empty()) return; } } stopf=true; cv.notify_all(); });
  for(auto&t:ts) t.join(); wd.join(); double mb=0; for(auto&x:st) mb=max(mb,x.t.z0);
  if(cert) fclose(cert); printf("%s nodes %lld leaves %lld maxdepth %d noviol %lld trouble %lld open %zu (max open bound %.6f) %.1fs progress %.6f\n",stopf?"TIMEOUT":"CLOSED",(long long)nodes,(long long)leaves,(int)maxd,(long long)noviol,(long long)trouble,st.size(),mb,chrono::duration<double>(chrono::steady_clock::now()-t0).count(),(double)done); }
