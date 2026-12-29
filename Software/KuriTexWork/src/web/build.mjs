// 拡張機能のビルド: node build.mjs <出力先>
import { build } from "esbuild";
import { cpSync, mkdirSync, rmSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
const out = process.argv[2] || "../../dist/extension", pj = "node_modules/pdfjs-dist/";
rmSync(out, { recursive: true, force: true });
mkdirSync(out, { recursive: true });
cpSync("static", out, { recursive: true });
writeFileSync(out + "/app.css", readFileSync("static/app.css", "utf8") + readFileSync("../common/notes.css", "utf8"));
cpSync("../../config/contents.json", out + "/contents.json"); // 公式の作品一覧
const r = await build({ entryPoints: { app: "src/main.js" }, outdir: out, bundle: true, format: "esm", target: "chrome128", minify: false, charset: "utf8", legalComments: "none", metafile: true });
cpSync(pj + "legacy/build/pdf.worker.min.mjs", out + "/pdf.worker.mjs");
for (const d of ["cmaps", "standard_fonts", "wasm", "iccs"]) cpSync(pj + d, `${out}/${d}`, { recursive: true });
rmSync(out + "/wasm/quickjs-eval.js", { force: true }); rmSync(out + "/wasm/quickjs-eval.wasm", { force: true }); // PDF 内スクリプトは使わない
const css = readFileSync(pj + "legacy/web/pdf_viewer.css", "utf8");
writeFileSync(out + "/pdf_viewer.css", css);
mkdirSync(out + "/images", { recursive: true });
for (const m of new Set([...css.matchAll(/url\("?(images\/[^")]+)"?\)/g)].map(m => m[1]))) cpSync(pj + "legacy/web/" + m, `${out}/${m}`);
// 同梱した部品のライセンス文を集める
const lic = process.argv[3];
if (lic) {
  rmSync(lic, { recursive: true, force: true }); mkdirSync(lic, { recursive: true });
  for (const n of new Set(Object.keys(r.metafile.inputs).map(f => /node_modules\/((?:@[^/]+\/)?[^/]+)/.exec(f)?.[1]).filter(Boolean))) {
    const v = JSON.parse(readFileSync(`node_modules/${n}/package.json`, "utf8")), file = readdirSync(`node_modules/${n}`).find(f => /^licen[sc]e/i.test(f));
    writeFileSync(`${lic}/${n.replace("/", "_")}.txt`, `${n} ${v.version}\n${v.license}\n\n${readFileSync(`node_modules/${n}/${file}`, "utf8")}`);
  }
}
