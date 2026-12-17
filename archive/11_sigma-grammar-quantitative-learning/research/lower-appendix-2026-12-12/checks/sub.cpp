// Untyped substitutability check: for every context (u,v), all factors x with uxv in L
// have the same distribution. Distribution signature = sum of random hashes of contexts.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static const u64 B1=1000003ULL, B2=911382323ULL;
int main(int argc,char**argv){
  ifstream in(argv[1]); vector<string> L; string s; while(in>>s) L.push_back(s);
  // prefix hashes (two independent polynomial hashes mod 2^64, combined)
  struct Occ{u64 f,c;}; vector<Occ> occ; occ.reserve(30000000);
  auto mix=[](u64 x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;};
  for(size_t w=0;w<L.size();w++){const string&t=L[w];int n=t.size();
    vector<u64> h1(n+1),h2(n+1),p1(n+1),p2(n+1);p1[0]=p2[0]=1;
    for(int i=0;i<n;i++){h1[i+1]=h1[i]*B1+t[i];h2[i+1]=h2[i]*B2+t[i];p1[i+1]=p1[i]*B1;p2[i+1]=p2[i]*B2;}
    auto H=[&](int i,int j){u64 a=h1[j]-h1[i]*p1[j-i],b=h2[j]-h2[i]*p2[j-i];return mix(a^mix(b+ (u64)(j-i)*0x9e3779b97f4a7c15ULL));};
    for(int i=0;i<=n;i++)for(int j=i;j<=n;j++){u64 f=H(i,j);u64 c=mix(H(0,i)*31+mix(H(j,n)+7));occ.push_back({f,c});}
  }
  fprintf(stderr,"occurrences %zu\n",occ.size());
  sort(occ.begin(),occ.end(),[](const Occ&a,const Occ&b){return a.f<b.f;});
  vector<u64> sig(occ.size()); size_t i=0, nf=0;
  while(i<occ.size()){size_t j=i;u64 S=0;while(j<occ.size()&&occ[j].f==occ[i].f){S+=mix(occ[j].c);j++;}
    for(size_t k=i;k<j;k++)sig[k]=S; i=j; nf++;}
  vector<pair<u64,u64>> cs(occ.size()); for(size_t k=0;k<occ.size();k++)cs[k]={occ[k].c,sig[k]};
  vector<Occ>().swap(occ); sort(cs.begin(),cs.end());
  size_t bad=0; for(size_t k=1;k<cs.size();k++) if(cs[k].first==cs[k-1].first&&cs[k].second!=cs[k-1].second) bad++;
  printf("words %zu factors %zu violations %zu\n",L.size(),nf,bad); return bad!=0;
}
