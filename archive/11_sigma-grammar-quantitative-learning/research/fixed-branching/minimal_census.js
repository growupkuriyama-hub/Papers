'use strict';
// One binary symbol and one leaf with observed value 0.
function census(q) {
  const A=Array.from({length:q},(_,i)=>i), full=(1<<q)-1;
  const words=(n,len,k)=>Array.from({length:len},(_,i)=>Math.floor(n/(k**i))%k);
  const enc=(v)=>v.join('');
  const compose=(f,g)=>g.map(i=>f[i]);
  const rank=(f)=>new Set(f).size;
  let onto=0,lg=0,abs=0,rel=0,none=0;
  const nullaryWitness={};
  for(let z=0;z<q**(q*q);z++){
    const T=words(z,q*q,q), bin=(x,y)=>T[q*x+y];
    const reach=new Set([0]);
    for(const x of reach) for(const y of reach) {
      reach.add(bin(x,y));reach.add(bin(y,x));
    }
    if(reach.size!==q)continue;
    onto++;
    const generators=A.flatMap(i=>[A.map(j=>bin(i,j)),A.map(j=>bin(j,i))]);
    const S=new Map(generators.map(f=>[enc(f),f]));
    for(const f of S.values()) for(const g of generators) {
      const h=compose(g,f);if(!S.has(enc(h)))S.set(enc(h),h);
    }
    const rho=Math.min(...[...S.values()].map(rank));
    const isLG=![...S.values()].some(e=>rank(e)>rho&&enc(compose(e,e))===enc(e));
    if(!S.has(enc(A)))S.set(enc(A),A);
    function conjunctive(X) {
      const xs=A.filter(x=>X&(1<<x)), k=xs.length;
      if(k<2)return false;
      for(let R=(X-1)&X;R;R=(R-1)&X) {
        const expected=xs.flatMap(x=>xs.map(y=>Boolean((R&(1<<x))&&(R&(1<<y)))));
        const constraints=new Set();
        for(const post of S.values()) {
          let good=0,bad=0;
          for(const x of A) {
            if(R&(1<<post[x]))good|=1<<x;
            else if(X&(1<<post[x]))bad|=1<<x;
          }
          if(good&&bad)constraints.add(good*(1<<q)+bad);
        }
        for(const a of S.values()) for(const b of S.values()) {
          let inMask=0,outMask=0;
          for(let i=0;i<k;i++)for(let j=0;j<k;j++){
            const bit=1<<bin(a[xs[i]],b[xs[j]]);
            if(expected[i*k+j])inMask|=bit;else outMask|=bit;
          }
          if(inMask&outMask)continue;
          for(const c of constraints) if((inMask&(c>>q))===inMask&&(outMask&(c&full))===outMask)return true;
        }
      }
      return false;
    }
    const absolute=conjunctive(full);
    const relative=!absolute&&A.some(i=>conjunctive(full^(1<<i)));
    if(isLG){if(absolute||relative)throw Error('LG conjunctive');lg++;}
    else if(absolute)abs++;
    else if(relative)rel++;
    else {none++;if(q===2)nullaryWitness[enc(T)]=true;}
  }
  return {q,onto,lg,abs,rel,none,nullaryWitness};
}
for(const q of [2,3])console.log(JSON.stringify(census(q)));
