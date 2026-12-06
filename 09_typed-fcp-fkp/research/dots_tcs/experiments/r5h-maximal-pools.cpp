// Search marker-free width-one maximal outputs; g++ -O3 -std=c++20
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
struct Model{
 int n,m; U full,seen; vector<pair<int,int>> e; vector<U> R,C,letters,A,X,Y,H;
 Model(int n_,uint64_t lang):n(n_),R(n),C(n){
  for(int i=0;i<n*n;i++)if(lang>>i&1){e.push_back({i/n,i%n});R[i/n]|=1u<<(i%n);C[i%n]|=1u<<(i/n);}
  m=e.size();full=(1u<<m)-1;seen=0;
  for(auto [a,b]:e){letters.push_back(1u<<a|1u<<b);seen|=letters.back();}
 }
 U alph(U p){U s=0;for(;p;p&=p-1)s|=letters[countr_zero(p)];return s;}
 U hyp(U p){
  U j=0,x=0,y=0;for(U b=p;b;b&=b-1){
   auto [a,c]=e[countr_zero(b)];x|=1u<<a;y|=1u<<c;j|=(1u<<a)|(1u<<c);
  }
  U h=0;
  auto add=[&](U q){
   if(!q)return;
   for(int i=0;i<m;i++)if(!(h>>i&1)){
    auto [a,b]=e[i];
    if((letters[i]&j)!=letters[i])continue;
    if(((q>>b&1)&&!(q&~R[a]))||((q>>a&1)&&!(q&~C[b])))h|=1u<<i;
   }
  };
  for(;x;x&=x-1)add(R[countr_zero(x)]&j);
  for(;y;y&=y-1)add(C[countr_zero(y)]&j);
  return h;
 }
 vector<U> maximal(){
  vector<U> p(m,full);
  for(int q=0;q<m;q++){
   auto [a,b]=e[q];for(int i=0;i<m;i++){
    auto [x,y]=e[i];
    for(U t:{R[x],C[y]})if(((t>>b&1)&&!(t&~R[a]))||((t>>a&1)&&!(t&~C[b])))p[q]&=~(1u<<i);
   }
  }
  sort(p.begin(),p.end());p.erase(unique(p.begin(),p.end()),p.end());
  erase_if(p,[&](U x){return alph(x)!=seen;});
  vector<U> z;for(U x:p){bool max=true;for(U y:p)if(x!=y&&(x&y)==x)max=false;if(max)z.push_back(x);}return z;
 }
 void show(U p){for(int i=0;i<m;i++)if(p>>i&1)cout<<char('a'+e[i].first)<<char('a'+e[i].second)<<' ';}
}; 
int main(int argc,char**argv){
 int n=argc>1?atoi(argv[1]):5, N=argc>2?atoi(argv[2]):50000;
 mt19937 rng(91206); long nL=0,nP=0,nHard=0,nHeur=0,nEx=0,wrongSorted=0;
 for(int rep=0;rep<N;rep++){
  uint64_t l=0;if(n==4)l=rep+1;else{int m=7+rng()%9;while(popcount(l)<m)l|=1ull<<(rng()%(n*n));}
  Model M(n,l);if(!M.full||M.m>=19)continue;
  if(any_of(M.letters.begin(),M.letters.end(),[&](U x){return (x&M.seen)!=x;}))abort();
  bool marker=false;for(int i=0;i<M.m;i++)if(M.alph(M.full^(1u<<i))!=M.seen)marker=true;
  if(marker)continue;
  nL++; auto pools=M.maximal();nP+=pools.size();
  for(U p:pools){
   U w=M.hyp(p);if(w==p)continue;
   bool local=false;for(U b=p;b;b&=b-1){U bit=b&-b;if(!(M.hyp(p^bit)&bit))local=true;}
   if(local)continue;nHard++;
   bool ordinary=false;
   for(int rep2=0;rep2<32&&!ordinary;rep2++){
    vector<U> seq;for(U b=p;b;b&=b-1)seq.push_back(b&-b);
    if(rep2)shuffle(seq.begin(),seq.end(),rng);
    U D=0,h=0;for(U e:seq){D|=e;if(!(h&e))h=M.hyp(D);}
    ordinary=(h==w); if(!rep2&&!ordinary)wrongSorted++;
   }
   if(ordinary){nHeur++;continue;}
   // Exhaust all q-safe paths (p itself omits q). Each state is a real reset pool.
   vector<bool> reach(1u<<M.m);reach[0]=true;
   bool hit=false;
   for(U a=0;a<=p&&!hit;a++)if(reach[a]){
    U h=M.hyp(a);
    if((w&h)==w){hit=true;break;}
    U buf=(p&h)&~a,rej=p&~h;
    for(U b=buf;;b=(b-1)&buf){
     for(U r=rej;r;r&=r-1)reach[a|b|(r&-r)]=true;
     if(!b)break;
    }
   }
   if(hit){nEx++;continue;}
   cout<<"q-specific maximal output unreachable; L=";M.show(M.full);cout<<" Pq=";M.show(p);cout<<" W=";M.show(w);cout<<"\n";
   // Any inexact hypothesis, possibly missing another edge, also refutes W.
   fill(reach.begin(),reach.end(),false); reach[0]=true;
   for(U a=0;a<=M.full&&!hit;a++)if(reach[a]){
    U h=M.hyp(a);if(h==M.full)continue;
    if((h&w)==w){hit=true;break;}
    U buf=h&~a,rej=M.full&~h;
    for(U b=buf;;b=(b-1)&buf){
     for(U r=rej;r;r&=r-1)reach[a|b|(r&-r)]=true;
     if(!b)break;
    }
   }
   cout<<"any inexact reachable output containing W: "<<hit<<"\n";if(!hit)return 0;
  }
 }
 cout<<"n="<<n<<" valid targets "<<nL<<" minimal compatible pools "<<nP<<" both tests failed "<<nHard<<" randomized order successes "<<nHeur<<" additional exhaustive successes "<<nEx<<"\n";
}
