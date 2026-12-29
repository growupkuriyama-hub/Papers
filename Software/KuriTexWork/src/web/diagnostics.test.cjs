// Run with node src/web/diagnostics.test.cjs
const fs=require('node:fs'),assert=require('node:assert/strict'),path=require('node:path');
const source=fs.readFileSync(path.join(__dirname,"static/diagnostics.js"),"utf8");
const calls=[];
let priv=true, conflict=false;
const chrome={permissions:{contains:async()=>true}};
const fetch=async(url,opt)=>{
  assert(url.startsWith('https://api.github.com/repos/growupkuriyama-hub/Research-Library'));
  calls.push(opt);return {ok:!(conflict&&opt.method==='PATCH'),status:422,json:async()=>({
    private:priv,visibility:priv?'private':'public',id:1392460302,full_name:'growupkuriyama-hub/Research-Library',
    object:{sha:'tip'},tree:{sha:'root'},sha:'tip'})};
};
eval(source.replace("return {attach,settings};","return {attach,settings,send,report,summary};"));
const d={raw:"MiKTeX 24.1\n! Error missing file not found\nC:\\Users\\Owner\\sample.tex\ngithub_pat_EXAMPLE\nAuthorization: Bearer xyz\nPRIVATE_MANUSCRIPT",
errors:[{line:417}],engine:'lualatex',version:'1.5.0',id:'gold',time:'test'};
(async()=>{
const {report,summary,send}=global.KTWDiagnostics;
assert(!/Owner|EXAMPLE|xyz/.test(report(d,true)));
assert(!summary(d).includes('PRIVATE_MANUSCRIPT'));assert(summary(d).includes('417'));
priv=false;await assert.rejects(send('example',summary(d),'time'),/非公開/);assert.equal(calls.length,1);
priv=true;await send('example',summary(d),'time');
const tree=JSON.parse(calls.find(c=>c.body?.includes('base_tree')).body);
assert.equal(tree.tree.length,2);assert.equal(tree.tree[0].path,'KuriTexWork/Diagnostics/latest.md');
assert(tree.tree[1].path.startsWith('KuriTexWork/Diagnostics/history/'));
assert.equal(JSON.parse(calls.at(-1).body).force,false);
conflict=true;await assert.rejects(send('example','test','time'),/422/);
console.log('PASS');
})();
