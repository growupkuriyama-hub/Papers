"use strict";
function checkParser(n) {
  const initial = "E"+n, edges = new Map(), todo=[initial], inverse=new Map();
  const parse = st=>st?st.split(","):[];
  while(todo.length) {
    const st=todo.pop();
    if(edges.has(st)) continue;
    const [top,...rest]=parse(st), i=top?Number(top.slice(1)):0;
    const p="E"+(i-1);
    const opts=!top?[]:top==="E0"?[["u",rest]]:
      top[0]==="E"?[["b",[p,p,"b"+i,...rest]],["c",[p,"c"+i,...rest]]]:
      [[top[0],rest]];
    const adj=opts.map(([a,r])=>[a,r.join(",")]); edges.set(st,adj);
    for(const [a,v] of adj) {
      const k=a+":"+v;
      if(inverse.has(k)&&inverse.get(k)!==st) throw Error("not injective: "+n);
      inverse.set(k,st);todo.push(v);
    }
  }
  const maps=new Map(), fibres=[];
  for(const start of edges.keys()) {
    const todo=[["",start]], out=new Map();
    while(todo.length) {
      const [w,stop]=todo.pop();
      if(!maps.has(w)) maps.set(w,[]);
      maps.get(w).push([start,stop]);
      if(!out.has(stop)) out.set(stop,[]);
      out.get(stop).push(w);
      for(const [a,v] of edges.get(stop)) todo.push([w+a,v]);
    }
    fibres.push(...out.values());
  }
  const sig=new Map([...maps].map(([w,v])=>[w,JSON.stringify(v)]));
  for(const words of fibres) {
    const v=sig.get(words[0]);
    for(const w of words) if(sig.get(w)!==v) throw Error("indistinguishable profile failed: "+n);
  }
  return "n="+n+" states="+edges.size+" factors="+maps.size+" transition fibres="+fibres.length;
}
function checkAlgebra(q) {
  const A=Array.from({length:q},(_,i)=>i), all=[];
  for(let i=0;i<q**q;i++) all.push(A.map(j=>Math.floor(i/q**j)%q));
  const mul=(f,g)=>g.map(j=>f[j]), key=f=>f.join(""), rank=f=>new Set(f).size;
  const eq=(f,g)=>key(f)===key(g);
  const power=f=>{let w=f;while(!eq(mul(w,w),w))w=mul(w,f);return w};
  let nonlg=0,total=0;
  for(let i=0;i<all.length;i++)for(let j=i;j<all.length;j++) {
    total++;
    const G=[all[i],all[j]], queue=[...G], S=new Map();
    for(let k=0;k<queue.length;k++){
      const f=queue[k];if(S.has(key(f)))continue;
      S.set(key(f),f); for(const g of G) queue.push(mul(g,f));
    }
    const sem=[...S.values()], rho=Math.min(...sem.map(rank));
    const e=sem.find(a=>rank(a)>rho&&eq(mul(a,a),a));
    if(!e)continue;
    nonlg++;
    const t=sem.find(a=>rank(a)===rho), z=power(mul(e,mul(t,e)));
    if(!eq(mul(e,z),z)||!eq(mul(z,e),z)||eq(e,z)||
      !A.some(x=>e[x]===x&&z[x]!==x&&e[z[x]]===z[x])) throw Error("local idempotents");
  }
  return "q="+q+" generator pairs="+total+" nonLG="+nonlg;
}
function run() {
  const result=[];
  for(let n=0;n<=4;n++) result.push(checkParser(n));
  for(let q=2;q<=3;q++) result.push(checkAlgebra(q));
  result.push("PASS");
  return result.join("\n");
}
if(typeof console!=="undefined")console.log(run());
