// Exhaustive compact XOR/XNOR regression, independent packed-incidence implementation.
// g++ -O3 -std=c++17 verify_xor_fast.cpp -o /tmp/p11-verify-xor
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Key {
    int a,b,c,d;
    bool operator==(const Key& x) const {return a==x.a&&b==x.b&&c==x.c&&d==x.d;}
};
struct Hash {
    size_t operator()(Key k) const {
        U h=0x9e3779b97f4a7c15ULL;
        for(auto x:{k.a,k.b,k.c,k.d}) h=(h^(U(x)+0x9e3779b97f4a7c15ULL))*(0xc2b2ae3d27d4eb4fULL);
        return h;
    }
};
struct Rec {int object,prefix,plug;};
struct Visit { int node,prefix,kind,pos,sibling; };
struct Arena {
    int delta,reset,leaf,padding,reset_mode; // 0=binary; 1=ternary dummy; 2=ternary active
    enum {a,R,F,f,r};
    vector<Key> tr;
    vector<int> val,tm;
    unordered_map<Key,int,Hash> ts, ps, zs, sibling_pairs;
    vector<int> pair_parity;
    vector<Rec> d0,d1;
    Arena(int d,int y,int x,int p=0,int mode=0):delta(d),reset(y),leaf(x),padding(p),reset_mode(mode) {tm.push_back(2);}
    int unary(int l,int)const{
        if(l==R)return reset;
        if(l==f||l==r)return 0;
        assert(false); return 0;
    }
    int tree(int l,int x=-1,int y=-1) {
        Key k{l,x,y,0}; auto [it, fresh]=ts.emplace(k,tr.size());
        if(fresh){
            tr.push_back(k); val.push_back(l==a?leaf:l==F?(val[x]^val[y]^delta):l==R&&reset_mode==2?val[x]:unary(l,val[x]));
        }
        return it->second;
    }
    int prefix(int prefix,int l,int pos,int sib){
        return ps.emplace(Key{prefix,l,pos,sib},ps.size()+1).first->second;
    }
    int pair_id(int x,int y){
        auto [it,fresh]=sibling_pairs.emplace(Key{x,y,0,0},pair_parity.size());
        if(fresh)pair_parity.push_back(val[x]^val[y]);
        return it->second;
    }
    int fac(int z,int l,int p,int sib) {
        Key k{z,l,p,sib};
        auto[it,fresh]=zs.emplace(k,tm.size());
        if(fresh){
            auto g=[&](int x){
                if(l==R&&reset_mode==2)return p==0?x:val[sib];
                if(l!=F)return unary(l,x);
                if(p==2)return pair_parity[sib]^delta^(padding==2?leaf^x:0);
                return x^val[sib]^delta;
            };
            tm.push_back(g(tm[z]&1)+2*g(tm[z]>>1));
        }
        return it->second;
    }
    void walk(int v,int k,vector<Visit>& path){
        d0.push_back({v,k,0}); d1.push_back({0,k,v});
        int z=0;
        for(auto it=path.rbegin();it!=path.rend();++it){
            z=fac(z,it->kind,it->pos,it->sibling);
            d1.push_back({z,it->prefix,v});
        }
        auto t=tr[v];
        if(t.a==a)return;
        path.push_back({v,k,t.a,0,t.c});
        walk(t.b,prefix(k,t.a,0,t.c),path);
        if(t.a==F || (t.a==R&&t.c>=0)){
            path.back()={v,k,t.a,1,t.b};
            walk(t.c,prefix(k,t.a,1,t.b),path);
            if(t.a==F&&padding){
                int s=pair_id(t.b,t.c);
                path.back()={v,k,t.a,2,s};
                walk(tree(a),prefix(k,t.a,2,s),path);
            }
        }
        path.pop_back();
    }
    struct Result{size_t objects,incidences,bad;};
    Result check(vector<Rec>& rs,const vector<int>& types){
        auto cmp=[](Rec a,Rec b){return tie(a.object,a.prefix,a.plug)<tie(b.object,b.prefix,b.plug);};
        auto eq=[](Rec a,Rec b){return tie(a.object,a.prefix,a.plug)==tie(b.object,b.prefix,b.plug);};
        sort(rs.begin(),rs.end(),cmp); rs.erase(unique(rs.begin(),rs.end(),eq),rs.end());
        // Fingerprints are only lookup hints: equality is confirmed by exact comparison.
        unordered_map<U,vector<int>> seen;
        vector<pair<size_t,size_t>> ranges;
        vector<int> classes(types.size(),-1);
        for(size_t i=0,j;i<rs.size();i=j) {
            U h=0x9e3779b97f4a7c15ULL;
            for(j=i;j<rs.size()&&rs[j].object==rs[i].object;++j){
                h=(h ^ ((U(rs[j].prefix)<<32)|U(rs[j].plug)))*1099511628211ULL;
            }
            auto& xs=seen[h]; int c=-1;
            for(int y:xs) {
                auto [a,b]=ranges[y]; if(b-a!=j-i)continue;
                if(equal(rs.begin()+a,rs.begin()+b,rs.begin()+i,[](Rec p,Rec q){
                    return p.prefix==q.prefix&&p.plug==q.plug;
                })){c=y;break;}
            }
            if(c<0){c=ranges.size(); ranges.emplace_back(i,j); xs.push_back(c);}
            classes[rs[i].object]=c;
        }
        size_t objects=count_if(classes.begin(),classes.end(),[](int x){return x>=0;});
        size_t bad=0;
        sort(rs.begin(),rs.end(),[&](Rec a,Rec b){
            return tie(a.prefix,a.plug,types[a.object])<tie(b.prefix,b.plug,types[b.object]);
        });
        for(size_t i=1;i<rs.size();++i){
            auto a=rs[i-1],b=rs[i];
            if(a.prefix==b.prefix&&a.plug==b.plug&&types[a.object]==types[b.object]
               &&classes[a.object]!=classes[b.object])++bad;
        }
        return {objects,rs.size(),bad};
    }
    array<Result,2> lang(vector<int> roots){
        sort(roots.begin(),roots.end());
        assert(adjacent_find(roots.begin(),roots.end())==roots.end());
        vector<Visit> path;
        for(auto r:roots)walk(r,0,path);
        return {check(d0,val),check(d1,tm)};
    }
};
vector<string> words(int n){
    if(n==0)return {"u"};
    auto W=words(n-1); vector<string> out;
    for(auto x:W){
        for(auto y:W)out.push_back("b"+x+y+"b");
        out.push_back("c"+x+"c");
    }
    return out;
}
int main(int argc,char**argv){
    int n=argc>=2?stoi(argv[1]):2, padding=argc>=3?stoi(argv[2]):0;
    assert(n==1 || n==2); assert(padding>=0 && padding<=2);
    int branch=argc>=4?stoi(argv[3]):0;
    assert(branch>=0&&branch<=2);
    if(branch==1)cout<<"binary constant reset, both orientations"<<endl;
    if(branch==2)cout<<"nonconstant binary projection reset via dummy slot"<<endl;
    if(padding)cout<<"ternary padding: "<<(padding==2?"active":"dummy")<<endl;
    {
        Arena t(0,0,0);
        int a=t.tree(t.a),f=t.tree(t.f,a);
        auto ys=t.lang({a,f,t.tree(t.r,a),t.tree(t.f,f)});
        assert(ys[0].bad>0&&ys[1].bad>0);
        cout<<"positive control: violations detected in sorts 0 and 1\n";
    }
    cout<<"delta y a n mode trees (sort0 objs incidences violations) (sort1 objs incidences violations)"<<endl;
    for(int d=0;d<2;d++)for(int y=0;y<2;y++)for(int a=0;a<2;a++){
        if(a==y&&d==y)continue;
        if(branch==2&&y!=a)continue;
        for(bool filtered:{false,true}){
            Arena t(d,y,a,padding,branch); int leaf=t.tree(t.a);
            vector<int> q{t.tree(t.R,leaf,branch?leaf:-1)};
            for(int j=0;j<4;j++){int u=q.back();q.push_back(t.tree(t.F,u,u));}
            int D=a!=y?leaf:t.tree(t.F,leaf,leaf);
            vector<int> roots;
            for(auto w:words(n)){
                bool has=w.find('c')!=string::npos;
                if(filtered&&!has)continue;
                w+="m";
                int dirs=w.size()-(branch==1?0:count(w.begin(),w.end(),'c'));
                for(int mask=0;mask<(1<<dirs);++mask){
                    int v=D,i=0;
                    for(auto p=w.rbegin();p!=w.rend();++p){
                        if(*p=='c'){
                            if(!branch)v=t.tree(t.R,v);
                            else if(branch==2)v=t.tree(t.R,leaf,v);
                            else if((mask>>i++)&1)v=t.tree(t.R,leaf,v);
                            else v=t.tree(t.R,v,leaf);
                            continue;
                        }
                        const int s=q[*p=='u'?1:*p=='b'?3:4];
                        if((mask>>i++)&1)v=t.tree(t.F,s,v);
                        else v=t.tree(t.F,v,s);
                    }
                    assert(t.val[v]==(has?y:t.val[D]));
                    roots.push_back(v);
                }
            }
            auto res=t.lang(roots);
            cout<<d<<" "<<y<<" "<<a<<" "<<n<<" "<<(filtered?"filter":"full")<<" "<<roots.size();
            for(auto z:res)cout<<" ("<<z.objects<<", "<<z.incidences<<", "<<z.bad<<")";
            cout<<endl;
            assert(res[0].bad==0&&res[1].bad==0);
        }
    }
}
