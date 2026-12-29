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
  static string Git(string args) {
    var si = new ProcessStartInfo("git.exe",args) {
      CreateNoWindow=true, UseShellExecute=false, WorkingDirectory=Tmp,
      RedirectStandardOutput=true, RedirectStandardError=true, RedirectStandardInput=true
    };
    using(var p=Process.Start(si)) {
      p.StandardInput.Close();
      var err=p.StandardError.ReadToEndAsync();
      string result=p.StandardOutput.ReadToEnd().Trim();
      p.WaitForExit();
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
    string[] files;
    using(var picker=new OpenFileDialog()) {
      picker.Title="Meを濃くする｜漫画の資料を選択";
      picker.Multiselect=true;
      picker.RestoreDirectory=true;
      picker.InitialDirectory=Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile),"Downloads");
      picker.Filter="すべてのファイル (*.*)|*.*";
      if(picker.ShowDialog()!=DialogResult.OK) return "";
      files=picker.FileNames;
    }
    var names=new HashSet<string>(StringComparer.OrdinalIgnoreCase);
    foreach(string f in files) {
      string name=Path.GetFileName(f);
      if(!names.Add(name) || name.Equals(".git",StringComparison.OrdinalIgnoreCase) ||
         name.Equals(".gitattributes",StringComparison.OrdinalIgnoreCase))
        throw new Exception("同名ファイルまたはGit設定ファイルがあります。選択し直してください。");
      if(new FileInfo(f).Length>=100L*1024*1024) throw new Exception("100 MiB以上の資料は分割してください。");
    }
    string batch=DateTime.UtcNow.ToString("yyyyMMdd-HHmmss")+"-"+Guid.NewGuid().ToString("N").Substring(0,8);
    string dest="KuriTexManga/Me/Inbox/"+batch+"/";
    if(MessageBox.Show("Research-Library / "+dest+"\n\n"+String.Join("\n",names)+"\n\n以上の"+files.Length+"件をGitHubへ保存しますか？",
      "Meを濃くする",MessageBoxButtons.OKCancel)!=DialogResult.OK) return "";
    Directory.CreateDirectory(Tmp);
    try {
      Git("clone --quiet --no-checkout --filter=blob:none --depth=1 --branch main "+Remote+" .");
      Git("read-tree HEAD");
      foreach(string f in files) {
        string oid=Git("hash-object -w --no-filters -- \""+f+"\"");
        Git("update-index --add --cacheinfo \"100644,"+oid+","+dest+Path.GetFileName(f)+"\"");
      }
      string tree=Git("write-tree");
      string commit=Git("commit-tree "+tree+" -p HEAD -m \"KuriTexManga Me Inbox "+batch+"\"");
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
      if(request["action"]!="import") return;
      message=Import();
    } catch(Exception e) { message=e.Message; }
    byte[] data=Encoding.UTF8.GetBytes(json.Serialize(new {message=message}));
    using(var writer=new BinaryWriter(Console.OpenStandardOutput())) {
      writer.Write(data.Length); writer.Write(data);
    }
  }
}
