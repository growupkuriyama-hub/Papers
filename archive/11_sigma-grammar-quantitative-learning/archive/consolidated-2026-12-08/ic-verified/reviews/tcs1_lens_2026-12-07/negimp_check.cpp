// Independent full (no cut bound) typed substitutability check, sorts 0 and 1,
// for the NAND/NOR codes of Theorem 8.4 at n=1 (all tag-mirror variants).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
static inline u64 mix(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
int LEAF; int KIND; vector<pair<int,int>> nodes; vector<int> val; unordered_map<u64,int> tid;
int F(int a,int b){ if(KIND==0) return 1-a; if(KIND==1) return (1-a)|b; return 1-(a&b);}
int mk(int l,int r){u64 k=((u64)l<<32)|(unsigned)r;auto it=tid.find(k);if(it!=tid.end())return it->second;int id=nodes.size();nodes.push_back({l,r});val.push_back(F(val[l],val[r]));tid[k]=id;return id;}
// contexts: Z ids (from v down to hole), K ids (from root down to hole)
struct H3{size_t operator()(const array<int,3>&a)const{return mix(((u64)a[0]<<42)^((u64)a[1]<<21)^(u64)a[2]);}};
unordered_map<array<int,3>,int,H3> zid,kid; vector<int> ztype; // ztype: bit0=f(0), bit1=f(1)
int Zstep(int dir,int sib,int z){array<int,3> k{dir,sib,z};auto it=zid.find(k);if(it!=zid.end())return it->second;int id=ztype.size();
 int base=ztype[z]; int f0,f1; int a0=base&1,a1=(base>>1)&1; int s=val[sib];
 if(dir==0){f0=F(a0,s);f1=F(a1,s);}else{f0=F(s,a0);f1=F(s,a1);} ztype.push_back(f0|(f1<<1)); zid[k]=id; return id;}
int nk=1; int Kstep(int K,int dir,int sib){array<int,3> k{K,dir,sib};auto it=kid.find(k);if(it!=kid.end())return it->second;kid[k]=nk;return nk++;}
struct Inc{int z,k,t;};
vector<Inc> I1; vector<pair<int,int>> I0; // (t,K)
vector<int> pathNode,pathDir,pathSib,pathK;
void dfs(int t,int K){
  I0.push_back({t,K});
  // sort-1: walk up from this position
  int z=0; I1.push_back({0,K,t});
  for(int i=(int)pathNode.size()-1;i>=0;i--){ z=Zstep(pathDir[i],pathSib[i],z); I1.push_back({z,pathK[i],t}); }
  if(t==0) return;
  auto [l,r]=nodes[t];
  pathNode.push_back(t);pathK.push_back(K);
  pathDir.push_back(0);pathSib.push_back(r); dfs(l,Kstep(K,0,r)); pathDir.pop_back();pathSib.pop_back();
  pathDir.push_back(1);pathSib.push_back(l); dfs(r,Kstep(K,1,l)); pathDir.pop_back();pathSib.pop_back();
  pathNode.pop_back();pathK.pop_back();
}
long long check(){
  // sort 1
  unordered_map<int,u64> zh; for(auto&x:I1) zh[x.z]+=mix(((u64)x.k<<32)^(u64)x.t);
  sort(I1.begin(),I1.end(),[](const Inc&a,const Inc&b){ if(a.k!=b.k)return a.k<b.k; if(a.t!=b.t)return a.t<b.t; int ta=ztype[a.z],tb=ztype[b.z]; if(ta!=tb)return ta<tb; return a.z<b.z;});
  long long viol=0;
  for(size_t i=0;i<I1.size();){size_t j=i; while(j<I1.size()&&I1[j].k==I1[i].k&&I1[j].t==I1[i].t&&ztype[I1[j].z]==ztype[I1[i].z]){ if(zh[I1[j].z]!=zh[I1[i].z]) viol++; j++;} i=j;}
  // sort 0
  unordered_map<int,u64> th; for(auto&x:I0) th[x.first]+=mix((u64)x.second*1315423911ULL+7);
  sort(I0.begin(),I0.end(),[](auto&a,auto&b){ if(a.second!=b.second)return a.second<b.second; if(val[a.first]!=val[b.first])return val[a.first]<val[b.first]; return a.first<b.first;});
  long long v0=0; for(size_t i=0;i<I0.size();){size_t j=i; while(j<I0.size()&&I0[j].second==I0[i].second&&val[I0[j].first]==val[I0[i].first]){ if(th[I0[j].first]!=th[I0[i].first]) v0++; j++;} i=j;}
  fprintf(stderr,"   sort0 incidences %zu violations %lld | sort1 incidences %zu distinct operands %zu violations %lld\n",I0.size(),v0,I1.size(),zh.size(),viol);
  return viol+v0;
}

vector<string> Wn(int n){ set<string> S{"u"}; for(int i=0;i<n;i++){ set<string> T; for(auto&x:S) for(auto&y:S) T.insert("b"+x+y+"b"); for(auto&x:S) T.insert("c"+x+"c"); S=T;} return vector<string>(S.begin(),S.end()); }
int main(int argc,char**argv){
  KIND=atoi(argv[1]); int n=atoi(argv[2]); LEAF=0;
  nodes.push_back({-1,-1}); val.push_back(LEAF); ztype.push_back(2);
  vector<int> P{0}; for(int j=1;j<=10;j++) P.push_back(mk(P.back(),P.back()));
  vector<int> L;
  for(auto&w:Wn(n)){
    int t;
    if(KIND==0){ t=P[10]; for(int i=w.size()-1;i>=0;i--){ char a=w[i]; if(a=='u') t=mk(mk(t,P[2]),P[0]); else if(a=='b') t=mk(mk(t,P[6]),P[4]); else t=mk(P[8],t);} }
    else { t=mk(P[8],0); for(int i=w.size()-1;i>=0;i--){ char a=w[i]; if(a=='u') t=mk(P[5],mk(P[3],t)); else if(a=='b') t=mk(P[6],mk(P[2],t)); else t=mk(t,P[4]);} }
    L.push_back(t);
  }
  int c0=0; for(int t:L) c0+= val[t]==0;
  fprintf(stderr,"kind=%s n=%d trees=%zu value0=%d\n",KIND==0?"negproj":"implication",n,L.size(),c0);
  long long bad=0;
  for(int pass=0;pass<2;pass++){ I0.clear(); I1.clear(); zid.clear(); kid.clear(); ztype.resize(1); nk=1;
    for(int t:L) if(pass==0 || val[t]==1) dfs(t,0);
    fprintf(stderr,"  %s:\n",pass==0?"full L_n":"filtered (value 1)"); bad+=check(); }
  printf(bad?"FAIL\n":"PASS\n"); return 0;
}
