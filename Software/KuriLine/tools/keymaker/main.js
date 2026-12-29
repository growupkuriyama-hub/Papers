// KuriLine の署名鍵を、このブラウザーの中だけで作る・読み直す。どこにも送らない（CSP で通信自体を禁止している）
import forge from "node-forge";
const $ = id => document.getElementById(id), b64 = b => forge.util.encode64(b);
let made = null;
const password = () => { // 紛らわしい文字を除いた 32 文字（約 186 ビット）
  const set = "ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz23456789"; let s = "";
  while (s.length < 32) for (const b of crypto.getRandomValues(new Uint8Array(64))) if (b < 228 && s.length < 32) s += set[b % 57];
  return s;
};
async function pair() {
  if (crypto.subtle) {
    const k = await crypto.subtle.generateKey({ name: "RSASSA-PKCS1-v1_5", modulusLength: 4096, publicExponent: new Uint8Array([1, 0, 1]), hash: "SHA-256" }, true, ["sign", "verify"]);
    const der = String.fromCharCode(...new Uint8Array(await crypto.subtle.exportKey("pkcs8", k.privateKey)));
    const priv = forge.pki.privateKeyFromAsn1(forge.asn1.fromDer(der));
    return { privateKey: priv, publicKey: forge.pki.setRsaPublicKey(priv.n, priv.e) };
  }
  throw new Error("このブラウザーでは鍵を作れません。PC の Chrome で開いてください。");
}
async function make() {
  const k = await pair(), c = forge.pki.createCertificate(), who = [{ name: "commonName", value: "KuriLine" }, { name: "organizationName", value: "growupkuriyama-hub" }];
  c.publicKey = k.publicKey; c.serialNumber = "01" + forge.util.bytesToHex(String.fromCharCode(...crypto.getRandomValues(new Uint8Array(15))));
  c.validity.notBefore = new Date(Date.now() - 864e5); c.validity.notAfter = new Date(Date.UTC(2126, 0, 1));
  c.setSubject(who); c.setIssuer(who); c.sign(k.privateKey, forge.md.sha256.create());
  const pw = password(), p12 = forge.asn1.toDer(forge.pkcs12.toPkcs12Asn1(k.privateKey, [c], pw, { friendlyName: "kuriline", algorithm: "aes256", count: 100000 })).getBytes();
  return open(p12, pw); // 作ったものを読み直せることまで確かめてから渡す
}
function open(bytes, pw) {
  let p; try { p = forge.pkcs12.pkcs12FromAsn1(forge.asn1.fromDer(bytes), pw); } catch { throw new Error("開けませんでした。ファイルかパスワードが違います。"); }
  const kb = p.getBags({ bagType: forge.pki.oids.pkcs8ShroudedKeyBag })[forge.pki.oids.pkcs8ShroudedKeyBag]?.[0], cb = p.getBags({ bagType: forge.pki.oids.certBag })[forge.pki.oids.certBag]?.[0];
  if (!kb || !cb || kb.attributes.friendlyName?.[0] !== "kuriline" || kb.key.n.compareTo(cb.cert.publicKey.n)) throw new Error("KuriLine の署名鍵ではありません。");
  return { bytes, pw, print: forge.md.sha256.create().update(forge.asn1.toDer(forge.pki.certificateToAsn1(cb.cert)).getBytes()).digest().toHex() };
}
function show(k, fresh) { made = k; $("start").hidden = true; $("out").hidden = false; $("save").hidden = !fresh; $("print").textContent = k.print; document.title = "KuriLine 署名鍵"; }
const fail = e => { $("err").textContent = e.message; };
const copy = (id, f) => { $(id).onclick = async () => { const t = f(); try { await navigator.clipboard.writeText(t); } catch { const a = document.createElement("textarea"); a.value = t; document.body.append(a); a.select(); document.execCommand("copy"); a.remove(); } const old = $(id).textContent; $(id).textContent = "コピーしました ✓"; setTimeout(() => { $(id).textContent = old; }, 1500); }; };
$("make").onclick = async () => { $("err").textContent = ""; $("make").disabled = true; $("make").textContent = "作っています…"; await new Promise(r => setTimeout(r, 50)); try { show(await make(), true); } catch (e) { fail(e); } finally { $("make").disabled = false; $("make").textContent = "新しい鍵を作る"; } };
$("load").onclick = async () => { $("err").textContent = ""; try { const f = $("file").files[0]; if (!f) throw new Error("控えのファイルを選んでください。"); const u = new Uint8Array(await f.arrayBuffer()); let s = ""; for (const x of u) s += String.fromCharCode(x); show(open(s, $("pw").value.trim()), false); $("pw").value = ""; } catch (e) { fail(e); } };
$("dl").onclick = () => { const u = Uint8Array.from(made.bytes, c => c.charCodeAt(0)), a = document.createElement("a"); a.href = URL.createObjectURL(new Blob([u], { type: "application/x-pkcs12" })); a.download = "KuriLine-signing-key.p12"; a.click(); };
copy("cpw", () => made.pw); copy("cks", () => b64(made.bytes)); copy("cpw2", () => made.pw);
copy("n1", () => "KURILINE_KEYSTORE_BASE64"); copy("n2", () => "KURILINE_KEYSTORE_PASSWORD");
addEventListener("beforeunload", e => { if (made && !$("save").hidden) e.preventDefault(); });
