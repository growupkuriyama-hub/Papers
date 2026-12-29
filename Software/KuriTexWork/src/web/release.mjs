// 配布フォルダーに release.json（版・変更点・全ファイルの照合値）を作る: node release.mjs <配布フォルダー>
import { createHash } from "node:crypto";
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
const root = process.argv[2] || "../..", version = JSON.parse(readFileSync(`${root}/extension/manifest.json`, "utf8")).version;
if (!readFileSync(`${root}/src/host/main.go`, "utf8").includes(`version       = "${version}"`)) throw Error("main.go と manifest.json の版が一致しません");
const log = readFileSync(`${root}/CHANGELOG_JA.md`, "utf8").split(/^## /m).find(s => s.startsWith(version));
if (!log) throw Error(`CHANGELOG_JA.md に ${version} の項がありません`);
const files = {};
for (const d of ["extension", "native-host/bin"]) for (const e of readdirSync(`${root}/${d}`, { recursive: true, withFileTypes: true })) if (e.isFile()) {
  const p = `${e.parentPath}/${e.name}`, rel = p.slice(p.indexOf(`/${d}/`, root.length - 1) + 1);
  files[rel] = createHash("sha256").update(readFileSync(p)).digest("hex");
}
writeFileSync(`${root}/release.json`, JSON.stringify({ version, notes: [...log.matchAll(/^- (.*)$/gm)].map(m => m[1]), files: Object.fromEntries(Object.entries(files).sort()) }, null, 1) + "\n");
