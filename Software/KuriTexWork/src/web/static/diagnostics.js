// Local logs stay in this tab. Never use the manuscript upload command.
globalThis.KTWDiagnostics = (() => {
  const repo = "growupkuriyama-hub/Research-Library", dir = "KuriTexWork/Diagnostics";
  const origin = { origins: ["https://api.github.com/*"] };
  const credentials = async () => (await chrome.storage.session.get("diagnostics")).diagnostics || {};
  const safe = value => String(value || "")
    .replace(/(?:github_pat_|gh[pousr]_|sk-)[\w-]+/gi, "[secret]")
    .replace(/^.*(?:authorization|bearer |password|token|api[_-]?key|秘密鍵|private key|cookie:|https?:\/\/|@[\w.-]+\.[a-z]+).*$/gim, "[redacted]")
    .replace(/(?:[a-z]:[\\/]|\\\\[^\\]|\/(?:home|Users|tmp|var|mnt|opt)\/)[^\r\n]*/gi, "[path]")
    .replace(/\b[A-Za-z0-9_=-]{36,}\b/g, "[redacted]").replace(/[\u0000-\u0008\u000b-\u001f]/g," ");
  const codes = [
    [/not found|not installed|cannot find/i,"ファイル・パッケージ未検出"],
    [/undefined control sequence/i,"未定義の命令"],
    [/capacity exceeded/i,"TeX容量超過"],
    [/font.*(?:error|not|fail)/i,"フォント関連"],
    [/missing \$ inserted/i,"数式区切り"],
    [/emergency stop/i,"緊急停止"],
    [/did not succeed/i,"エンジン異常終了"]
  ];
  function summary(d) {
    const kinds = codes.filter(([rx]) => rx.test(d.raw)).map(x=>x[1]);
    const lines = [...new Set(d.errors.map(x=>Number(x.line)).filter(n=>Number.isSafeInteger(n)&&n>0))];
    const runtime = d.raw.match(/(?:MiKTeX|TeX Live)[ /-]*[0-9.]+/i)?.[0] || "不明";
    return ["# KuriTexWork 組版診断", "", d.time + " JST", "作品ID: " + d.id,
      "版: " + d.version + " / " + d.engine + " / " + runtime,
      "エラー数: " + d.errors.length, "行: " + (lines.join(", ") || "不明"),
      "ログ内の手掛かり: " + (kinds.join("、") || "分類外")].join("\n");
  }
  function report(d, full=false) {
    const text = safe(d.raw).split("\n");
    const focus = new Set();
    text.forEach((l,i)=>{if (/^!|error|failed|not found|^l\.\d+|capacity exceeded|did not succeed/i.test(l))
      for(let j=i-2;j<=i+3;j++)focus.add(j);});
    const context = text.filter((_,i)=>focus.has(i)||i>=text.length-24).slice(-90);
    return summary(d)+"\n作品: "+safe(d.title)+" / "+safe(d.tex)+"\n\n"+
      (full?"ログ全文（伏字処理後）":"エラー周辺とログ末尾（抜粋）")+"\n\n"+
      (full?text:context).map(l=>"    "+l).join("\n");
  }
  async function send(token, content, stamp) {
    if (!token || !await chrome.permissions.contains(origin)) throw Error("「診断設定」でGitHub接続を設定してください。");
    if (new TextEncoder().encode(content).length>3000000) throw Error("ログが大きすぎます。抜粋で送信してください。");
    async function api(path, method="GET", data) {
      let r;
      try {
        r=await fetch("https://api.github.com/repos/"+repo+path,{method,cache:"no-store",redirect:"error",credentials:"omit",
          signal:AbortSignal.timeout(20000),headers:{Authorization:"Bearer "+token,"Content-Type":"application/json"},
          body:data?JSON.stringify(data):undefined});
      } catch {throw Error("通信を確認できません。GitHubの履歴を確認してください。");}
      if(!r.ok) throw Error("GitHub "+r.status+"（認証、権限、または他の更新との競合を確認）");
      return r.json();
    }
    const check=async()=>{
      const m=await api("");
      if(m.private!==true || m.visibility!=="private" || m.id!==1392460302 || m.full_name!==repo)
        throw Error("非公開の送信先を確認できないため中止しました。");
    };
    await check();
    const head=await api("/git/ref/heads/main"), parent=head.object.sha;
    const base=await api("/git/commits/"+parent);
    const paths=["latest.md","history/"+stamp+"-"+crypto.randomUUID()+".md"];
    const tree=await api("/git/trees","POST",{base_tree:base.tree.sha,tree:paths.map(n=>({path:dir+"/"+n,mode:"100644",type:"blob",content}))});
    const commit=await api("/git/commits","POST",{message:"KuriTexWork 組版診断 "+stamp,parents:[parent],tree:tree.sha});
    await check();
    const result=await api("/git/refs/heads/main","PATCH",{sha:commit.sha,force:false});
    if(result.object.sha!==commit.sha)throw Error("更新結果を確認できません。");
    return commit.sha;
  }
  function node(tag,text,props={}){return Object.assign(document.createElement(tag),{textContent:text},props);}
  const button=(name,onclick)=>node("button",name,{type:"button",onclick});
  function dialog(title){
    const d=node("dialog","");d.addEventListener("keydown",e=>e.stopPropagation());d.append(node("h2",title));document.body.append(d);
    d.onclose=()=>d.remove();return d;
  }
  async function settings(){
    const prev=await credentials(),d=dialog("診断設定 ｜ GitHub");
    const input=node("input","",{type:"password",autocomplete:"off",placeholder:prev.token?"設定済み（空欄で維持）":"github_pat_…"});
    const auto=node("input","",{type:"checkbox",checked:!!prev.auto}),label=node("label","");
    label.append(auto," 全作品で自動送信（作品ID・日時・版・エンジン・行番号・エラー分類のみ）");
    const status=node("p","");
    d.append(node("p",repo+" のみ。Fine-grained token の Contents を Read and write に設定。トークンと設定はChromeの今回のセッションだけ保持します。"),
      node("a","GitHubでトークンを作成 ↗",{href:"https://github.com/settings/personal-access-tokens/new",target:"_blank",rel:"noopener noreferrer"}),
      node("p","トークンはこの入力欄のみ。チャットや原稿に貼らないでください。"),input,node("hr",""),label,status,
      button("キャンセル",()=>d.close()),button("切断・自動送信を解除",async()=>{await chrome.storage.session.remove("diagnostics");d.close();}),
      button("保存",async()=>{
        const token=input.value.trim()||prev.token;
        if(!/^github_pat_[A-Za-z0-9_]+$/.test(token||"")){status.textContent="Fine-grained tokenを入力してください。";return;}
        try{
          if(!await chrome.permissions.request(origin)){status.textContent="GitHubへのアクセスが許可されませんでした。";return;}
          await chrome.storage.session.set({diagnostics:{token,auto:auto.checked}});d.close();
        }catch{status.textContent="設定を保存できませんでした。";}
      }));
    d.showModal();
  }
  function attach({host,info,engine,errors,version,pre,bar,say}){
    const time=new Date(Date.now()+9*3600000).toISOString().slice(0,19).replace("T"," ");
    const stamp=time.replace(/\D/g,"");
    const rawErrors=errors.map(e=>[e.file,e.line,e.ja,e.msg].filter(Boolean).join(" ")).join("\n");
    const ready=host.call("log",{work:info.id}).then(r=>r.log||"（ログなし）",()=>"（ログ取得失敗）").then(log=>({
      time,id:info.id,title:info.title,tex:info.tex,engine,errors,version,raw:rawErrors+"\n"+log
    }));
    let busy=false;
    async function push(token,body) {
      if(busy)return;busy=true;
      try{say("診断を送信中…",true);const sha=await send(token,body,stamp);say("診断を保存しました（"+sha.slice(0,7)+"）",true);}
      catch(e){say("診断送信を確認できません。"+e.message,true);}
      finally{busy=false;}
    }
    async function preview(){
      const data=await ready,d=dialog("AIに相談 ｜ 送信内容を確認");
      const area=node("textarea","",{value:report(data),spellcheck:false});
      area.style.cssText="width:100%;height:38vh;box-sizing:border-box";
      const status=node("p","");
      d.append(node("p",repo+" の "+dir+"/latest.md と履歴に保存します。AIへの通知はありません。原稿の一部やパス等が残ることがあります。不要な行は削除してください。"),
        button("抜粋に戻す",()=>area.value=report(data)),button("全文を入れる",()=>area.value=report(data,true)),area,status,
        button("閉じる",()=>d.close()),button("診断設定",settings),
        button("確認して送信",async()=>{
          const {token}=await credentials();
          if(!token){status.textContent="診断設定で接続し、もう一度送信してください。";return;}
          if(!area.value.trim()||busy)return;
          const body=area.value;d.close();await push(token,body);
        }));
      d.showModal();
    }
    bar.style.flexWrap="wrap";
    const close=bar.lastElementChild;
    const copy=button("📋 エラーをコピー",async()=>{
      const text=report(await ready);
      try{await navigator.clipboard.writeText(text);say("エラー情報をコピーしました");}
      catch{const d=dialog("Ctrl+C でコピー"),t=node("textarea","",{value:text,rows:12,cols:60});d.append(t,button("閉じる",()=>d.close()));d.showModal();t.select();}
    });
    const log=button("ログ全文",async()=>{pre.textContent=(await ready).raw;pre.hidden=!pre.hidden;if(!pre.hidden)pre.scrollTop=pre.scrollHeight;});
    close.previousElementSibling.replaceWith(copy,log,button("🤖 AIに相談",preview),button("診断設定",settings));
    ready.then(async data=>{const c=await credentials();if(c.auto&&c.token)await push(c.token,summary(data));}).catch(()=>say("診断設定を読み取れませんでした"));
  }
  return {attach,settings};
})();
