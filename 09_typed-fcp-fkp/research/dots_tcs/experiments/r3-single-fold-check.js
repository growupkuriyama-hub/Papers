
const range=n=>Array.from({length:n},(_,i)=>i);
const rev=x=>[...x].reverse().join("");
const nums=(n,alpha)=>range(2**n).map(k=>range(n).map(j=>alpha[(k>>j)&1]).join(""));
const coding=x=>rev(x).replaceAll("0","2").replaceAll("1","3");
function target(n){
 const F=new Set(["e","z"]); const m=Math.floor(.4*n);
 for(const y of nums(m,"23")){F.add("d"+y);for(const x of nums(n-m,"01"))F.add("j"+x+y);}
 for(const i of range(n+1))for(const x of nums(i,"01")){
  const a=x+"#"+coding(x),b=x+"#z";
  F.add("u"+"h".repeat(i)+"$"+a);F.add("v"+"h".repeat(i)+"$"+b);
  if(i===n){ const y=coding(x);F.add("a"+a);F.add("a"+x+"#"+y[0]+"h"+y.slice(1)); }
 }
 for(const i of range(n))for(const x of nums(i,"23"))F.add("w"+"h".repeat(i)+"$"+x);
 for(const y of nums(n-1,"23"))for(const b of "23"){F.add("g"+b+"h"+y);F.add(b+"h"+y);}return F;
}
const raw="0123#azduvh$egwj";
const encoded=["P","U",...Array.from(raw,a=>"s"+a)];
for(const a of raw.replace("#","")+"_")for(const b of raw.replace("#","")+"_")if(a+b!=="__")encoded.push(a+b);
const enc=w=>{
 const [x,y,...z]=w.split("#");if(y===undefined||z.length)return ["U",...[...w].map(x=>"s"+x)];
 const a=rev(x);return ["P",...range(Math.max(a.length,y.length)).map(i=>(a[i]||"_")+(y[i]||"_"))];
};
function dec(w){
 if(w[0]==="U"){let x="";for(const a of w.slice(1)){if(a[0]!=="s"||a.length!==2||!raw.includes(a[1]))return null;x+=a[1];}return x.split("#").length===2?null:x;}
 if(w[0]!=="P")return null;
 let x="",y="",end=[false,false];for(const a of w.slice(1)){
  if(a.length!==2||a==="__"||a.includes("#")||a[0]==="s")return null;
  for(let i=0;i<2;i++)if(a[i]==="_")end[i]=true;else if(end[i]||!raw.includes(a[i]))return null;
  if(a[0]!=="_")x+=a[0];if(a[1]!=="_")y+=a[1];
 }
 return rev(x)+"#"+y;
}
const key=w=>w.join("|");
function run(n){
 const L=target(n), T=[{yes:false,w:[],to:new Map()}], active=new Set();
 for(const w of L){const W=enc(w);if(dec(W)!==w)throw Error("roundtrip");let q=0;for(const a of W){active.add(a);if(!T[q].to.has(a)){T[q].to.set(a,T.length);T.push({yes:false,w:[...T[q].w,a],to:new Map()});}q=T[q].to.get(a);}T[q].yes=true;}
 const alphabet=[...active,encoded.find(a=>!active.has(a))];
 const signatures=new Map(), ids=[], cover=new Map();
 for(let q=T.length-1;q>=0;--q){
  const t=T[q], k=JSON.stringify([t.yes,[...t.to].map(([a,j])=>[a,ids[j]]).sort()]);
  if(!signatures.has(k)){signatures.set(k,signatures.size);let i=q;while(!T[i].yes)i=T[i].to.values().next().value;cover.set(signatures.get(k),T[i].w);}ids[q]=signatures.get(k);
 }
 const W=[...new Map([...cover.values()].map(p=>[key(p),p])).values()];
 function learn(D){
  const ps=new Map(), completion=new Map(), memo=new Map();let originalMQ=0;
  for(const w of D)for(let i=0;i<=w.length;i++){const p=w.slice(0,i),s=w.slice(i);ps.set(key(p),p);completion.set(key(p),s);}
  const P=[...ps.values()], E=[[]], e0=0;
  let rows=new Map(),split=0,H;
  const query=w=>{const k=key(w);if(!memo.has(k)){const a=dec(w);if(a!==null)originalMQ++;memo.set(k,a!==null&&L.has(a)?1:0);}return memo.get(k);};
  const row=w=>{const k=key(w);if(!rows.has(k))rows.set(k,E.map(e=>query(w.concat(e))).join(""));return rows.get(k);};
  for(;;){
   const reps=new Map();let added;
   outer:for(const p of P){const r=row(p);if(!r.includes('1')){added=completion.get(key(p));break;}if(!reps.has(r)){reps.set(r,p);continue;}
    const q=reps.get(r);for(const a of alphabet){const x=row([...p,a]),y=row([...q,a]);if(x!==y){added=[a,...E[[...x].findIndex((b,i)=>b!==y[i])]];break outer;}}
   }
   if(added){E.push(added);rows=new Map();split++;if(split>signatures.size)throw Error("refinement");continue;}
   H={start:row([]),accept:b=>b!=="-"&&b[e0]==="1",go:(b,c)=>{if(b==="-")return "-";const r=row([...reps.get(b),c]);return reps.has(r)?r:"-";}};
   break;
  }
  const visited=new Set(), todo=[[0,H.start]];
  while(todo.length){
   const [a,b]=todo.pop(),k=a+":"+b;if(visited.has(k))continue;visited.add(k);
   if((a!==-1&&T[a].yes)!==H.accept(b))throw Error("language mismatch n="+n);
   for(const c of alphabet)todo.push([a===-1?-1:T[a].to.get(c)??-1,H.go(b,c)]);
  }
  return {split,tableCells:memo.size,originalMQ,product:visited.size};
 }
 
 const G=[...["u","v","w","g","j"].map((tag,i)=>[...L].filter(w=>w.startsWith(i>=3?tag:tag+"h".repeat(i===2?n-1:n)+"$")))];
 const variants=[0,1,2,3,4,5,6,7].map(seed=>{
  const x=nums(n,"01")[(37*seed+17)%2**n], y=x.replaceAll("0","T").replaceAll("1","0").replaceAll("T","1");
  return G.map((group,i)=>group[(seed*37+(i+1)*17)%group.length]).concat([x,y].map(z=>{const r=coding(z);return "a"+z+"#"+r[0]+"h"+r.slice(1);}));
 });
 const results=variants.map(v=>{
   const seen=new Set([ids[0]]);for(const w of v){let q=0;for(const a of enc(w)){q=T[q].to.get(a);seen.add(ids[q]);}}
   if(seen.size!==signatures.size)throw Error("seven carriers do not cover residuals");
   return learn(v.map(enc));
 });
 if(L.size!==10*2**n+2**Math.floor(.4*n)-1)throw Error("wrong population");
 return {n,words:L.size,live:signatures.size,groupSizes:G.map(x=>x.length),variants:results};
}
for(const n of [2,3,4,5,6,7,8])console.log(JSON.stringify(run(n)));

