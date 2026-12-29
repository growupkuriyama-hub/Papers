using System;
using System.IO;
using System.Text;
using System.Diagnostics;
using System.Windows.Forms;
using System.Collections.Generic;
using System.Web.Script.Serialization;

public static class MangaMe {
  const string Remote = "https://github.com/growupkuriyama-hub/Research-Library.git";
  static readonly string Tmp = Path.Combine(Path.GetTempPath(),"ktw-"+Guid.NewGuid().ToString("N"));
  static readonly BinaryWriter Output=new BinaryWriter(Console.OpenStandardOutput());
  static volatile bool Cancelled;
  static string stage="起動中";
  static void Send(string message,bool done) {
    var data=Encoding.UTF8.GetBytes(new JavaScriptSerializer().Serialize(new {message=message,done=done}));
    Output.Write(data.Length); Output.Write(data); Output.Flush();
  }
  static void Step(string name) {
    stage=name;
    if(Cancelled) throw new OperationCanceledException();
    Send(stage,false);
  }
  static void StopGit(Process p) {
    if(p.HasExited) return;
    try {
      var si=new ProcessStartInfo(Path.Combine(Environment.SystemDirectory,"taskkill.exe"),"/PID "+p.Id+" /T /F") {
        UseShellExecute=false,CreateNoWindow=true,RedirectStandardOutput=true,RedirectStandardError=true
      };
      using(var kill=Process.Start(si)) kill.WaitForExit(3000);
    } catch(Exception) {}
    if(!p.HasExited) p.Kill();
  }
  static string Git(string args,string input=null) {
    var si = new ProcessStartInfo("git.exe",args) {
      CreateNoWindow=true, UseShellExecute=false, WorkingDirectory=Tmp,
      RedirectStandardOutput=true, RedirectStandardError=true, RedirectStandardInput=true
    };
    si.EnvironmentVariables["GIT_TERMINAL_PROMPT"]="0";
    if(Cancelled) throw new OperationCanceledException();
    using(var p=Process.Start(si)) {

      var err=p.StandardError.ReadToEndAsync();
      var output=p.StandardOutput.ReadToEndAsync();
      if(input!=null) {
        var bytes=Encoding.UTF8.GetBytes(input);
        p.StandardInput.BaseStream.Write(bytes,0,bytes.Length);
      }
      p.StandardInput.Close();
      var timer=Stopwatch.StartNew();
      while(!p.WaitForExit(200)) {
        if(Cancelled || timer.Elapsed.TotalMinutes>=5) {
          StopGit(p);
          if(Cancelled) throw new OperationCanceledException();
          throw new Exception("Git の応答が5分以内にありませんでした。");
        }
      }
      if(!System.Threading.Tasks.Task.WaitAll(new System.Threading.Tasks.Task[]{output,err},5000))
        throw new Exception("Git の応答が終了しませんでした。");
      string result=output.Result.Trim();
      if(p.ExitCode!=0) {
        string msg=err.Result;
        if(msg.Contains("non-fast-forward") || msg.Contains("fetch first"))
          throw new Exception("ほかの更新が先に入りました。再度選択してください。");
        throw new Exception("Git の処理を確認できません。認証と通信、Git のユーザー設定を確認してください。再送前に Inbox を確認してください。");
      }
      return result;
    }
  }
  static string Import() {
    Step("ファイル選択待ち（背面なら Alt+Tab）");
    using(var owner=new Form {TopMost=true,ShowInTaskbar=false,Opacity=0,StartPosition=FormStartPosition.CenterScreen}) {
    owner.Show(); owner.Activate();
    string[] files;
    using(var picker=new OpenFileDialog()) {
      picker.Title="Meを濃くする｜漫画の資料を選択";
      picker.Multiselect=true;
      picker.RestoreDirectory=true;
      picker.InitialDirectory=Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile),"Downloads");
      picker.Filter="すべてのファイル (*.*)|*.*";
      if(picker.ShowDialog(owner)!=DialogResult.OK) return "";
      files=picker.FileNames;
    }
    long total=0,largest=0;
    var names=new HashSet<string>(StringComparer.OrdinalIgnoreCase);
    foreach(string f in files) {
      string name=Path.GetFileName(f);
      if(!names.Add(name) || name.Equals(".git",StringComparison.OrdinalIgnoreCase) ||
         name.Equals(".gitattributes",StringComparison.OrdinalIgnoreCase))
        throw new Exception("同名ファイルまたはGit設定ファイルがあります。選択し直してください。");
      long bytes=new FileInfo(f).Length; total+=bytes; largest=Math.Max(largest,bytes);
      if(bytes>=100L*1024*1024) throw new Exception("100 MiB以上の資料は分割してください。");
    }
    if(total>=2000000000L) throw new Exception("合計2 GB以上です。複数回に分けてください。");
    string volume=String.Format("合計 {0:N2} MB（push 上限2 GBの目安 {1:P1}）  最大 {2:N2} / 100 MiB",total/1e6,total/2e9,largest/1048576.0);
    string batch=DateTime.UtcNow.ToString("yyyyMMdd-HHmmss")+"-"+Guid.NewGuid().ToString("N").Substring(0,8);
    string dest="KuriTexManga/Me/Inbox/"+batch+"/";
    Step("保存確認待ち "+volume);
    if(MessageBox.Show(owner,volume+"\nResearch-Library / "+dest+"\n\n"+String.Join("\n",names)+"\n\n以上の"+files.Length+"件をGitHubへ保存しますか？",
      "Meを濃くする",MessageBoxButtons.OKCancel)!=DialogResult.OK) return "";
    owner.Hide();
    Directory.CreateDirectory(Tmp);
    try {
      Step("GitHubに接続・取得中（認証画面を確認）");
      Git("clone --quiet --no-checkout --filter=blob:none --depth=1 --branch main "+Remote+" .");
      Step("保存先を準備中");
      Git("read-tree HEAD");
      int index=0;
      var changes=new StringBuilder();
      foreach(string f in files) {
        Step("資料を読み込み中 "+(++index)+"/"+files.Length);
        string oid=Git("hash-object -w --no-filters -- \""+f+"\"");
        changes.Append("100644 ").Append(oid).Append('\t').Append(dest).Append(Path.GetFileName(f)).Append('\n');
      }
      Step("登録中");
      Git("update-index --index-info",changes.ToString());
      Step("コミット作成中");
      string tree=Git("write-tree --missing-ok");
      string commit=Git("commit-tree "+tree+" -p HEAD -m \"KuriTexManga Me Inbox "+batch+"\"");
      Step("GitHubへ送信中");
      Git("push --quiet origin "+commit+":refs/heads/main");
      return files.Length+"件を保存しました。\n"+dest+"\n次は「Me同期🔄」を押してください。";
    } finally {
      try {
        foreach(string file in Directory.GetFiles(Tmp,"*",SearchOption.AllDirectories))
          File.SetAttributes(file,FileAttributes.Normal);
        Directory.Delete(Tmp,true);
      } catch(IOException) {} catch(UnauthorizedAccessException) {}
    }
  }
  }
  // Use GitHub CLI authentication only. No tokens, paths or raw responses go to the tab.
  static void Capacity() {
    var sizes=new Dictionary<string,long>();
    foreach(string repo in new[]{"Research-Library","Papers"}) {
      try {
        var si=new ProcessStartInfo("gh.exe","api --hostname github.com repos/growupkuriyama-hub/"+repo+" --jq .size") {
          UseShellExecute=false,CreateNoWindow=true,RedirectStandardOutput=true,RedirectStandardError=true,RedirectStandardInput=true
        };
        si.EnvironmentVariables["GH_PROMPT_DISABLED"]="1";
        using(var p=Process.Start(si)) {
          p.StandardInput.Close();
          var output=p.StandardOutput.ReadToEndAsync();
          p.StandardError.ReadToEndAsync();
          if(!p.WaitForExit(9000)) { p.Kill(); continue; }
          long kb;
          if(p.ExitCode==0 && long.TryParse(output.Result.Trim(),out kb) && kb>=0) sizes[repo]=kb;
        }
      } catch(Exception) {}
    }
    Send(new JavaScriptSerializer().Serialize(sizes),true);
  }
  [STAThread]
  public static void Main(string[] args) {
    if(args.Length==0 || args[0]!="chrome-extension://apififlnmpgilpopjoefpaagagbgbplb/") return;
    var json=new JavaScriptSerializer();
    string message="";
    try {
      var reader=new BinaryReader(Console.OpenStandardInput());
      int len=reader.ReadInt32();
      if(len<=0 || len>256) return;
      var request=json.Deserialize<Dictionary<string,string>>(Encoding.UTF8.GetString(reader.ReadBytes(len)));
      if(request["action"]=="capacity") { Capacity(); return; }
      if(request["action"]!="import") return;
      var monitor=new System.Threading.Thread(new System.Threading.ThreadStart(delegate {
        try { reader.ReadInt32(); } catch(Exception) {}
        Cancelled=true;
      }));
      monitor.IsBackground=true; monitor.Start();
      message=Import();
    } catch(OperationCanceledException) { message="中止しました。"; }
      catch(Exception e) { message=stage+"："+e.Message; }
    try { Send(message,true); } catch(IOException) {}
  }
}
