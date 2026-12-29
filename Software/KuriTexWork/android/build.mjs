// Android 版のビルド: node build.mjs → site/（公開するファイル一式）
// EMBED=1 OUT=場所 で、KuriLine（Software/KuriLine）の左タブに同梱する組み込み版を作る。単独の PWA 版の内容は変わらない
import { build } from "esbuild";
import { createHash } from "node:crypto";
import { cpSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
const out = process.env.OUT || "site", pj = "node_modules/pdfjs-dist/", rel = JSON.parse(readFileSync("release.json", "utf8")), version = process.env.VERSION || rel.version, embed = process.env.EMBED === "1";
rmSync(out, { recursive: true, force: true }); mkdirSync(out + "/cmaps", { recursive: true });
cpSync("static", out, { recursive: true });
writeFileSync(out + "/app.css", readFileSync("static/app.css", "utf8") + readFileSync("../src/common/notes.css", "utf8") + (embed ? readFileSync("static/embed.css", "utf8") : ""));
rmSync(out + "/embed.css", { force: true });
cpSync("../config/contents.json", out + "/contents.json");
const opt = { bundle: true, target: embed ? "chrome111" : "chrome128", minify: true, charset: "utf8", legalComments: "none", define: { VERSION: JSON.stringify(version), EMBED: String(embed) } };
await build({ ...opt, entryPoints: ["src/main.js"], outfile: out + "/app.js", format: "esm" });
if (embed) for (const f of ["manifest.webmanifest", "icon512.png"]) rmSync(`${out}/${f}`, { force: true });
else await build({ ...opt, entryPoints: ["src/sw.js"], outfile: out + "/sw.js", format: "iife" });
cpSync(pj + "legacy/build/pdf.worker.min.mjs", out + "/pdf.worker.mjs");
// 文字対応表は日本語用だけを同梱する
for (const f of readdirSync(pj + "cmaps")) if (/^(H|V|Adobe-Japan1.*|UniJIS.*|90ms.*|90pv.*|83pv.*|78.*|Add.*|EUC-[HV]|Ext.*|RKSJ.*|Hankaku|Hiragana|Katakana|Roman|WP-Symbol|NWP.*)\.bcmap$|^LICENSE$/.test(f)) cpSync(pj + "cmaps/" + f, `${out}/cmaps/${f}`);
for (const d of ["standard_fonts", "wasm", "iccs"]) cpSync(pj + d, `${out}/${d}`, { recursive: true });
for (const f of ["quickjs-eval.js", "quickjs-eval.wasm"]) rmSync(`${out}/wasm/${f}`, { force: true });
cpSync(pj + "LICENSE", out + "/LICENSE-pdfjs.txt");
const css = readFileSync(pj + "legacy/web/pdf_viewer.css", "utf8");
writeFileSync(out + "/pdf_viewer.css", css); mkdirSync(out + "/images", { recursive: true });
for (const m of new Set([...css.matchAll(/url\("?(images\/[^")]+)"?\)/g)].map(m => m[1]))) cpSync(pj + "legacy/web/" + m, `${out}/${m}`);
const files = {};
for (const e of readdirSync(out, { recursive: true, withFileTypes: true })) if (e.isFile()) {
  const p = `${e.parentPath}/${e.name}`.replaceAll("\\", "/"), k = p.slice(out.length + 1);
  if (k !== "sw.js") files[k] = createHash("sha256").update(readFileSync(p)).digest("hex");
}
writeFileSync(out + "/version.json", JSON.stringify({ version, notes: rel.notes, files: Object.fromEntries(Object.entries(files).sort()) }, null, 1) + "\n");
console.log(version, Object.keys(files).length, "files");
