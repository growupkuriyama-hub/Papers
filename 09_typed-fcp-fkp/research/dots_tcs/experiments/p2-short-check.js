function bits(n,a="01"){return n?bits(n-1,a).flatMap(x=>[x+a[0],x+a[1]]):[""]}
const bar=x=>[...x].reverse().map(c=>c==="0"?"2":"3").join("");
for(let n=2;n<=8;n++){
 const L=new Set(["z","d","e"]), P=new Set(["e"]);
 for(let i=0;i<=n;i++)for(const x of bits(i)){L.add("u"+"h".repeat(i)+"$"+x+"#"+bar(x));L.add("v"+"h".repeat(i)+"$"+x+"#z");if(i===n){L.add("a"+x+"#"+bar(x));L.add("a"+x+"#z");P.add("a"+x+"#z");}}
 for(const b of "23")for(const y of bits(n-1,"23")){L.add("g"+b+"h"+y);P.add("g"+b+"h"+y);}
 for(let i=0;i<n;i++)for(const y of bits(i,"23"))L.add("w"+"h".repeat(i)+"$"+y);
 const assert=(a,msg)=>{if(!a)throw Error(msg);};
 for(const x of bits(n)){const pre="a"+x+"#",by=bar(x);const q=[...L].filter(v=>v.startsWith(pre)).map(v=>v.slice(pre.length));
 assert(q.length===2&&q.includes("z")&&q.includes(by),"quotient");
 assert(!L.has(by)&&P.has("g"+by[0]+"h"+by.slice(1))&&![...P].some(w=>w.includes(by)),"negative/pool");
 assert([...L].filter(w=>w.includes(by)).length===2,"carriers");}
 for(const word of L){let count=0;for(let i=0;i+n<=word.length;i++)if(/^[23]+$/.test(word.slice(i,i+n)))count++;assert(count<=1,"single interval");}
 assert([...L].filter(w=>w.startsWith("e")).join("")==="e","epsilon");
 console.log({n,target:L.size,preamble:P.size,neededTests:bits(n).length,maxLength:Math.max(...[...L].map(w=>w.length))});
}
