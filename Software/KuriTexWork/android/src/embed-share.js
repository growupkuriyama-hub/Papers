// KuriLine に組み込んだときだけ動く。WebView には navigator.share がないので、同じ形で使えるようにして、PDF を KuriLine 本体に渡す。
// 共有を使う機能は、navigator.canShare / navigator.share を使って書けば、KuriLine でもそのまま動く（PDF 1件まで）
if (EMBED) {
  let port, wait; const ready = new Promise(r => wait = r);
  addEventListener("message", e => { if (e.data === "share-port" && e.ports[0]) { port = e.ports[0]; wait(); } }); // 作品を開くたびに新しい口が来て、前の口は閉じる
  const ok = d => d?.files?.length === 1 && d.files[0].type === "application/pdf";
  const share = async d => {
    if (!ok(d)) throw new TypeError("PDF 1件だけを送れます");
    await ready; const f = d.files[0], b = new Uint8Array(await f.arrayBuffer()), N = 3 * 65536;
    port.postMessage("b:" + b.length + ":" + f.name);
    for (let i = 0; i < b.length; i += N) { let s = ""; for (let j = i; j < Math.min(i + N, b.length); j += 8192) s += String.fromCharCode(...b.subarray(j, Math.min(j + 8192, i + N))); port.postMessage("d:" + btoa(s)); }
    const r = await new Promise(res => { port.onmessage = e => res(e.data); port.postMessage("e:"); });
    if (r !== "ok") throw new DOMException("共有画面を開けませんでした", "NotAllowedError");
  };
  Object.defineProperties(navigator, { canShare: { value: ok, configurable: true }, share: { value: share, configurable: true } });
}
