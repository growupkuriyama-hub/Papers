"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const src = fs.readFileSync(process.argv[2] || __dirname+"/src/main.js","utf8");
const code = src.slice(src.indexOf("function ktwBreaks("),src.indexOf("\n}",src.indexOf("async function run(_event"))+2);
function doc(text) {
  const rows=text.split("\n");
  return {length:text.length,lines:rows.length, text,eq:d=>text===d.text,line(n){
    const from=rows.slice(0,n-1).join("\n").length+(n>1?1:0);
    return {from,to:from+rows[n-1].length,text:rows[n-1]};
  }};
}
async function check(state) {
  const original=doc("あ\n\n"+"\\".repeat(3)+"\n\nい\n\n\\\\\n\nう");
  const errors=[3,8].map(line=>({line,main:true,msg:"LaTeX Error: There's no line here to end."}));
  let failedCompile={doc:original},savedDoc=original,ready=true,writable=true,dirty=false,updating=false,compiling=null,compiled=null,savePending=false;
  const info={id:"sample"},info2=info,ui={},channel=null,pdf={};
  let backup, runs=0, locked=false;
  const chrome={storage:{local:{set:async obj=>{backup=obj["firstAid:sample"].text;}}}};
  const editor={doc:original,get text(){return this.doc.text},track:d=>({doc:d}),untrack(){},setReadOnly(v){locked=v},view:{dispatch({changes}){
    let s=editor.text;
    for (const c of [changes].flat().reverse())s=s.slice(0,c.from)+(c.insert.text||c.insert)+s.slice(c.to);
    editor.doc=doc(s);dirty=true;
  }}};
  const host={call:async()=>{runs++;assert(locked);return {ok:state==="ok",stopped:state==="stop",errors,ms:10}}};
  const save=async()=>{savedDoc=editor.doc;dirty=false;return true},saveNow=save,serial=f=>f();
  const say=()=>{},setRunIcon=say,showGeneration=say,hideOutput=say,showErrors=say,loadPdf=say,errorDialog=e=>{throw e};
  const {ktwBreaks,ktwFirstAid}=eval(code+"\n;({ktwBreaks,ktwFirstAid})");
  assert.equal(ktwBreaks(doc("あ\n\\\\\n"),[errors[0]]).length,0);
  if(state==="stale") dirty=true;
  if(state==="other") errors[1].msg="Undefined control sequence";
  await ktwFirstAid({errors},failedCompile);
  const skip=["other","stale"].includes(state);
  assert.equal(runs,skip?0:1);
  assert.equal(backup,skip?undefined:original.text);
  assert.equal(locked,false);
  assert.equal(savedDoc.text,state==="ok"?"あ\n\n\\vspace{\\baselineskip}\n\nい\n\n\\vspace{\\baselineskip}\n\nう":original.text);
  assert.equal(editor.text,savedDoc.text);
}
(async()=>{for(const state of ["ok","fail","stop","stale","other"])await check(state)})().catch(e=>{console.error(e);process.exitCode=1});
