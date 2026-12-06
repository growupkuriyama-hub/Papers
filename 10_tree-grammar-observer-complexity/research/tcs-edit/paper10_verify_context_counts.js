// node paper10_verify_context_counts.js
// Independent exhaustive test via the lowest common ancestor decomposition.
const im=(t,n)=>t.reduce((z,b,i)=>z+b*n**i,0);
function test(f,n,onlyPairs=false){
 const id=Array.from({length:n},(_,i)=>i), gen=[];
 for(let j=0;j<n;j++)gen.push(id.map(k=>f[j*n+k]),id.map(k=>f[k*n+j]));
 const mon=[id], seen=new Set([im(id,n)]);
 for(let i=0;i<mon.length;i++)for(const t of gen){
  const a=mon[i].map(x=>t[x]),u=im(a,n);
  if(!seen.has(u)){seen.add(u);mon.push(a);}
 }
 const pairs=id.flatMap(p=>id.filter(q=>p!==q).map(q=>[p,q]));
 if(onlyPairs){
  // For each source pair only the reachable ordered images of that pair
  // under a common translation matter, for both the inputs and the result.
  const reverse=new Map();
  for(const z of pairs)for(const t of mon){
   const key=im(z.map(x=>t[x]),n), out=reverse.get(key)??new Set();
   out.add(im(z,n)); reverse.set(key,out);
  }
  for(const [p,q] of pairs){
   const projections=new Map(mon.map(t=>[im([t[p],t[q]],n),[t[p],t[q]]])).values();
   const images=[...projections], wanted=im([p,q],n);
   for(const [a,b] of images)for(const [c,d] of images){
    const A=f[a*n+c], B=f[a*n+d], C=f[b*n+c], D=f[b*n+d];
    for(const u of mon)if(u[A]===p&&u[B]===q&&u[C]===q&&u[D]===q)return true;
   }
  }
  return false;
 }
 let absolute=false, rooted2=false, relative2=false;
 for(const a of mon)for(const b of mon){
  const z=id.flatMap(x=>id.map(y=>f[n*a[x]+b[y]]));
  for(const [p,q] of pairs)if(z[n*p+p]===p&&z[n*p+q]===q&&z[n*q+p]===q&&z[n*q+q]===q)rooted2=true;
  if(rooted2)relative2=true;
  for(const u of mon){
   if(absolute&&relative2)break;
   const t=z.map(x=>u[x]);
   if(!absolute)for(let R=1;R<(1<<n)-1;R++){
    if(id.every(x=>id.every(y=>((R>>t[n*x+y])&1)===(((R>>x)&1)&((R>>y)&1))))){absolute=true;break;}
   }
   if(!relative2)for(const [p,q] of pairs)if(t[n*p+p]===p&&t[n*p+q]===q&&t[n*q+p]===q&&t[n*q+q]===q)relative2=true;
  }
 }
 return [absolute,rooted2,relative2].join("/");
}
let count={},ex={};
for(let i=0;i<3**9;i++){let j=i;const f=Array.from({length:9},()=>{let m=j%3;j=Math.floor(j/3);return m;});
 let k=test(f,3);count[k]=(count[k]??0)+1;ex[k]??=f;}
console.log("size 3: absolute/rooted pair/any pair",count,ex);
for(const n of [3,4]){
 const at=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)at.push([i,j]);
 let two=0,qua=0,both=0,other=0,notes={};
 for(let i=0;i<n**at.length;i++){let v=i,f=Array(n*n).fill(0);for(let x=0;x<n;x++)f[x*n+x]=x;
  for(const [x,y] of at){f[x*n+y]=f[y*n+x]=v%n;v=Math.floor(v/n);}
  const q=Array.from({length:n},(_,x)=>new Set(f.slice(x*n,(x+1)*n)).size===n).every(Boolean);
  const t=test(f,n,true);two+=t;qua+=q;both+=t&&q;
  if(!t&&!q){
   const cuts=Array.from({length:n},(_,s)=>s).filter(s=>{
    const color=x=>Number(x===s);
    const pair=Array.from({length:n},(_,x)=>x).flatMap(x=>Array.from({length:n},(_,y)=>[x,y]));
    return pair.every(([x,y])=>color(f[n*x+y])===Number(color(x)&&color(y))) ||
           pair.every(([x,y])=>color(f[n*x+y])===Number(color(x)||color(y)));
   });
   if(cuts.length===0)throw Error("Unexplained table: "+f);
   other++;notes[i]=cuts;
  }
 }
 console.log("commutative idempotent",n,{two,qua,both,other,notes});
}

