// 補助プログラム（Native Messaging）との通信
const HOST = "com.kuritexwork.host";

export class HostError extends Error {
  constructor(e) { super(e.msg); this.code = e.code; this.detail = e.detail || ""; }
}

function b64bytes(s) {
  if (Uint8Array.fromBase64) return Uint8Array.fromBase64(s);
  const t = atob(s), a = new Uint8Array(t.length);
  for (let i = 0; i < t.length; i++) a[i] = t.charCodeAt(i);
  return a;
}
function join(list) {
  const out = new Uint8Array(list.reduce((n, a) => n + a.length, 0));
  let o = 0;
  for (const a of list) { out.set(a, o); o += a.length; }
  return out;
}

export class Host {
  #port = null; #seq = 0; #wait = new Map();

  #connect() {
    const port = chrome.runtime.connectNative(HOST);
    port.onMessage.addListener(m => this.#receive(m));
    port.onDisconnect.addListener(() => {
      const why = chrome.runtime.lastError?.message || "";
      if (this.#port === port) this.#port = null;
      const missing = /not found|forbidden/i.test(why);
      const err = new HostError({
        code: missing ? "nohost" : "disconnected",
        msg: missing ? "KuriTexWork の補助プログラムが見つかりません。\ninstaller フォルダーの install.bat を実行し、Chrome を再起動してください。"
          : "補助プログラムとの接続が切れました。もう一度操作してください。",
        detail: why,
      });
      for (const w of this.#wait.values()) w.reject(err);
      this.#wait.clear();
    });
    this.#port = port;
  }

  // 応答は { result, bin }。大きなデータは分割されて届く
  send(cmd, args = {}, onProgress) {
    if (!this.#port) this.#connect();
    const id = ++this.#seq;
    return new Promise((resolve, reject) => {
      this.#wait.set(id, { resolve, reject, onProgress, bin: [], json: [] });
      try { this.#port.postMessage({ id, cmd, args }); } catch (e) { this.#wait.delete(id); reject(e); }
    });
  }
  async call(cmd, args, onProgress) { return (await this.send(cmd, args, onProgress)).result; }

  #receive(m) {
    const w = this.#wait.get(m.id);
    if (!w) return;
    if (m.progress) return w.onProgress?.(m.progress);
    if (m.chunk) return void w[m.chunk].push(b64bytes(m.data));
    this.#wait.delete(m.id);
    if (m.error) return w.reject(new HostError(m.error));
    const result = w.json.length ? JSON.parse(new TextDecoder().decode(join(w.json))) : m.result;
    w.resolve({ result, bin: w.bin.length ? join(w.bin) : null });
  }
}
