// 実ブラウザ試験の土台。GitHub の代わりにローカルの bare リポジトリを使う（本物の GitHub には一切接続しない）
import { createRequire } from "node:module";
import { execFileSync } from "node:child_process";
import fs from "node:fs"; import path from "node:path"; import os from "node:os";
const require = createRequire(process.env.PLAYWRIGHT_DIR || "/opt/npm-tools/node_modules/");
export const { chromium } = require("playwright");
export const root = path.resolve(import.meta.dirname, "../..");
const defaultExt = fs.existsSync(path.join(root, "extension")) ? path.join(root, "extension") : path.join(root, "dist/extension");
export const EXT = "apififlnmpgilpopjoefpaagagbgbplb";
export const sh = (cwd, ...a) => execFileSync(a[0], a.slice(1), { cwd, env: process.env, stdio: ["ignore", "pipe", "pipe"] }).toString().trim();
export const DIR = "Translations/01_kanazawa-formal-grammar";

export function setup(src) {
  const base = fs.mkdtempSync(path.join(os.tmpdir(), "ktw 試験 "));
  const home = path.join(base, "栗山 のPC", "KuriTexWork"), gh = path.join(base, "gh"), other = path.join(base, "other"), profile = path.join(base, "profile");
  const remote = path.join(gh, "growupkuriyama-hub", "Research-Library.git");
  fs.mkdirSync(path.dirname(remote), { recursive: true });
  fs.writeFileSync(path.join(base, "gitconfig"), `[user]\n name=Test\n email=t@example.com\n[init]\n defaultBranch=main\n[url "file://${gh}/"]\n insteadOf=https://github.com/\n`);
  Object.assign(process.env, { GIT_CONFIG_GLOBAL: path.join(base, "gitconfig"), GIT_CONFIG_NOSYSTEM: "1", LC_ALL: "C.UTF-8", PATH: "/usr/bin:/usr/local/go/bin:" + process.env.PATH });
  sh(base, "git", "init", "-q", "--bare", remote);
  sh(remote, "git", "config", "uploadpack.allowFilter", "true"); sh(remote, "git", "config", "uploadpack.allowAnySHA1InWant", "true");
  sh(base, "git", "clone", "-q", remote, other);
  fs.cpSync(src, path.join(other, DIR), { recursive: true });
  fs.mkdirSync(path.join(other, "Essays/02_shogatsu"), { recursive: true });
  fs.writeFileSync(path.join(other, "Essays/02_shogatsu/main.tex"), "\\documentclass{ltjtarticle}\n\\begin{document}\n\\section{いやな正月}\n縦書きの随筆の試験である。\n\n二番目の段落である。\n\\end{document}\n");
  fs.writeFileSync(path.join(other, "secret.txt"), "TOP-SECRET");
  sh(other, "git", "add", "-A"); sh(other, "git", "commit", "-qm", "init"); sh(other, "git", "push", "-q", "origin", "HEAD:main");
  // インストール済みの状態を作る
  fs.mkdirSync(path.join(home, "app"), { recursive: true }); fs.mkdirSync(path.join(home, "config"), { recursive: true });
  sh(path.join(root, "src/host"), "go", "build", "-o", path.join(home, "app/kuritexwork-host"), ".");
  const conf = JSON.parse(fs.readFileSync(path.join(root, "config/contents.json"), "utf8"));
  conf.contents = conf.contents.filter(c => c.id === "kanazawa"); // 試験は2作品で行う
  conf.contents.push({ id: "shogatsu", title: "いやな正月", repository: "growupkuriyama-hub/Research-Library", branch: "main", directory: "Essays/02_shogatsu", tex: "main.tex", pdf: "main.pdf", engine: "lualatex" });
  fs.writeFileSync(path.join(home, "config/contents.json"), JSON.stringify(conf));
  const reg = "/etc/opt/chrome_for_testing/native-messaging-hosts"; // Chrome for Testing（Linux）の公式の登録場所
  fs.mkdirSync(reg, { recursive: true });
  fs.writeFileSync(path.join(reg, "com.kuritexwork.host.json"), JSON.stringify({ name: "com.kuritexwork.host", description: "t", path: path.join(home, "app/kuritexwork-host"), type: "stdio", allowed_origins: [`chrome-extension://${EXT}/`] }));
  return { base, home, remote, other, profile, tex: path.join(home, "works/kanazawa/main.tex"),
    launch: (ext = defaultExt) => chromium.launchPersistentContext(profile, { headless: true, channel: "chromium", viewport: { width: 1500, height: 900 }, locale: "ja-JP", args: [`--disable-extensions-except=${ext}`, `--load-extension=${ext}`] }),
    show: f => sh(remote, "git", "show", "main:" + f),
    head: () => sh(remote, "git", "rev-parse", "main"),
    otherEdit(from, to) { sh(other, "git", "pull", "-q", "origin", "main"); const p = path.join(other, DIR, "main.tex"), s = fs.readFileSync(p, "utf8"); if (!s.includes(from)) throw Error("no " + from); fs.writeFileSync(p, s.replace(from, to)); sh(other, "git", "commit", "-qam", "other"); sh(other, "git", "push", "-q", "origin", "HEAD:main"); },
  };
}
export const url = id => `chrome-extension://${EXT}/editor.html${id ? "?id=" + id : ""}`;
