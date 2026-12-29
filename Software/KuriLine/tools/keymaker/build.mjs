// 署名鍵を作るページ: npm ci && node build.mjs → KuriLine-key.html（1つのファイル。通信しない）
import { build } from "esbuild";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
const r = await build({ entryPoints: ["main.js"], bundle: true, minify: true, charset: "utf8", target: "chrome100", format: "iife", write: false, define: { global: "globalThis" }, legalComments: "none" });
const js = r.outputFiles[0].text.replaceAll("</script", "<\\/script"), hash = createHash("sha256").update(js).digest("base64");
writeFileSync("KuriLine-key.html", readFileSync("page.html", "utf8").replace("{{HASH}}", () => hash).replace("{{JS}}", () => js));
