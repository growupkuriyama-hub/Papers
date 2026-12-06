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
int main(){
 mt19937 rng(3306);
 for(int rep=0;rep<3000000;rep++){
  int n=5,m=7+rng()%10; U L=0;while(popcount(L)<m)L|=1u<<(rng()%25);
  Model M(n,L);U a=rng()&M.full;if(M.alph(a)!=M.seen)continue;
  U h=M.hyp(a),data=0,actual=0;
  for(U b=a;b;b&=b-1){U e=b&-b;data|=e;if(!(actual&e))actual=M.hyp(data);}
  if(h!=actual)continue;
  for(U b=M.full&~h;b;b&=b-1){
   U e=b&-b,he=M.hyp(a|e);
   for(U c=b^e;c;c&=c-1){
    U f=c&-c;if(!(he&f))continue;
    U hf=M.hyp(a|f);if(!(hf&e)||!(he&~hf)||!(hf&~he))continue;
    cout<<"L=";M.show(M.full);cout<<" prefix=";M.show(a);cout<<" h=";M.show(h);
    cout<<" e=";M.show(e);cout<<" f=";M.show(f);cout<<" H(e)=";M.show(he);cout<<" H(f)=";M.show(hf);
    cout<<"\n";return 0;
   }
  }
 }
 cout<<"No mutual absorption example\n";
}
