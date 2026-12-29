const assert = require("node:assert/strict");
const buttons = [];
let clip, msg;
const el = () => ({style:{},append(){},after(){},focus(){},select(){},showModal(){},setAttribute(){},insertBefore(){}});
global.document = {createElement(tag){const e=el(); if(tag==='button') buttons.push(e); return e},getElementById:el,body:el()};
let receive, disconnect, sent;
global.chrome={runtime:{connectNative:()=>({
  onMessage:{addListener:f=>receive=f},onDisconnect:{addListener:f=>disconnect=f},
  postMessage:data=>sent=data.action,disconnect:()=>disconnect()
})}};
global.alert = s => msg=s;
Object.defineProperty(global,'navigator',{value:{clipboard:{writeText:async s=>clip=s}}});
require('../extension/manga-me.js');
(async()=>{
 const [copy,,,add,sync]=buttons;
 copy.click=copy.onclick;
 sync.onclick();
 assert.match(clip,/KuriTexManga\/Me\/Inbox/);
 navigator.clipboard.writeText=async()=>{throw Error()};
 await copy.onclick();
 const stop=buttons[5];
 add.onclick();
 assert.equal(sent,"import");
 receive({done:false,message:"ファイル選択待ち"});
 assert.match(add.textContent,/待ち 0:00/);
 receive({done:false,message:"資料を読み込み中 1\/2"});
 assert.match(add.textContent,/1\/2/);
 assert.equal(sync.disabled,true);
 receive({done:true,message:"2件を保存しました"});
 assert.equal(msg,"2件を保存しました");
 assert.equal(sync.disabled,false);
 add.onclick();stop.onclick();assert.equal(sent,"cancel");
 receive({done:true,message:"中止しました。"});
 assert.match(msg,/中止/);
 add.onclick();disconnect();assert.match(msg,/切断/);
 assert.equal(add.disabled,false);
 console.log('Clipboard, stages, elapsed, finish, cancel and disconnect OK');
})();
