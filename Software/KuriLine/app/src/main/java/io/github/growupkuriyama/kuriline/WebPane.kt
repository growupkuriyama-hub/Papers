package io.github.growupkuriyama.kuriline

import android.annotation.SuppressLint
import android.app.Activity
import android.app.AlertDialog
import android.content.ActivityNotFoundException
import android.content.Intent
import android.net.Uri
import android.text.InputType
import android.view.Gravity
import android.view.ViewGroup
import android.webkit.*
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.TextView
import java.io.ByteArrayInputStream
import java.io.IOException

/**
 * 左タブ。APK に同梱した KuriTexWork を表示する。
 * ページから端末の機能を呼ぶ入口（addJavascriptInterface）は作らない。LINE や更新の情報も渡さない。例外は、PDF 1件を共有画面に渡す口だけ（ShareOut）。
 */
class WebPane(private val act: Activity, private val onReading: (Boolean) -> Unit) : FrameLayout(act) {
    private var web: WebView? = null
    private val share = ShareOut(act)
    private var files: ValueCallback<Array<Uri>>? = null
    /** 開いている作品の id。一覧なら空 */
    var work = ""; private set

    fun open(id: String) { if (WORK.matches(id)) build(id) }

    @SuppressLint("SetJavaScriptEnabled")
    private fun build(id: String) {
        web?.let { removeView(it); it.destroy() }
        val w = WebView(act); web = w
        w.settings.apply {
            javaScriptEnabled = true; domStorageEnabled = true
            allowFileAccess = false; allowContentAccess = false
            mixedContentMode = WebSettings.MIXED_CONTENT_NEVER_ALLOW
            setSupportMultipleWindows(false); setGeolocationEnabled(false); textZoom = 100
        }
        CookieManager.getInstance().setAcceptCookie(false)
        w.webViewClient = client; w.webChromeClient = chrome
        addView(w, 0, LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))
        w.loadUrl(HOME + if (id.isEmpty()) "" else "#$id")
    }

    fun key() { web?.evaluateJavascript("document.getElementById('key').click()", null) }

    /** 「戻る」を左タブの中で使ったら true */
    fun back(): Boolean {
        val w = web ?: return false
        if (work.isEmpty()) return false
        if (w.canGoBack()) w.goBack() else w.evaluateJavascript("location.hash=''", null)
        return true
    }
    fun destroy() { share.close(); web?.destroy(); web = null }

    fun picked(result: Int, data: Intent?) { files?.onReceiveValue(WebChromeClient.FileChooserParams.parseResult(result, data)); files = null }

    private val client = object : WebViewClient() {
        override fun shouldInterceptRequest(view: WebView, q: WebResourceRequest): WebResourceResponse? {
            val u = q.url
            if (u.scheme == "https" && u.host == HOST) return asset(u.path ?: "")
            if (u.scheme == "https" && u.host in GITHUB) return null
            return deny(403) // それ以外へは通信させない
        }
        override fun shouldOverrideUrlLoading(view: WebView, q: WebResourceRequest): Boolean {
            if (q.url.scheme == "https" && q.url.host == HOST && q.url.path == "/ktw/index.html") return false
            if (q.isForMainFrame && (q.url.scheme == "https" || q.url.scheme == "http")) // 外部のページは、普段のブラウザーで開く
                try { act.startActivity(Intent(Intent.ACTION_VIEW, q.url).addCategory(Intent.CATEGORY_BROWSABLE)) } catch (_: ActivityNotFoundException) { }
            return true
        }
        override fun doUpdateVisitedHistory(view: WebView, url: String, isReload: Boolean) {
            work = (Uri.parse(url).fragment ?: "").takeIf { WORK.matches(it) } ?: ""
            onReading(work.isNotEmpty())
        }
        override fun onPageFinished(view: WebView, url: String) { if (view === web && url.startsWith(HOME)) share.attach(view) }
        override fun onRenderProcessGone(view: WebView, detail: RenderProcessGoneDetail): Boolean {
            if (view === web) post { build(work) } // メモリー不足などで画面だけが落ちたとき。同じ作品を開き直す
            return true
        }
    }

    private val chrome = object : WebChromeClient() {
        override fun onShowFileChooser(view: WebView, cb: ValueCallback<Array<Uri>>, p: FileChooserParams): Boolean {
            files?.onReceiveValue(null); files = cb
            @Suppress("DEPRECATION")
            try { act.startActivityForResult(p.createIntent(), MainActivity.PICK_FILE) } catch (_: ActivityNotFoundException) { files = null; return false }
            return true
        }
        override fun onJsAlert(view: WebView, url: String, message: String, r: JsResult): Boolean {
            AlertDialog.Builder(act).setMessage(message).setPositiveButton("閉じる", null).setOnDismissListener { r.confirm() }.show(); return true
        }
        override fun onJsConfirm(view: WebView, url: String, message: String, r: JsResult): Boolean {
            var ok = false
            AlertDialog.Builder(act).setMessage(message).setPositiveButton("はい") { _, _ -> ok = true }.setNegativeButton("いいえ", null).setOnDismissListener { if (ok) r.confirm() else r.cancel() }.show(); return true
        }
        override fun onJsPrompt(view: WebView, url: String, message: String, value: String?, r: JsPromptResult): Boolean {
            var out: String? = null
            val e = EditText(act).apply { setText(value); if ("番号" in message) inputType = InputType.TYPE_CLASS_NUMBER }
            AlertDialog.Builder(act).setTitle(message).setView(e).setPositiveButton("決定") { _, _ -> out = e.text.toString() }.setNegativeButton("やめる", null)
                .setOnDismissListener { out?.let { r.confirm(it) } ?: r.cancel() }.show().window?.setSoftInputMode(android.view.WindowManager.LayoutParams.SOFT_INPUT_STATE_VISIBLE)
            e.requestFocus(); return true
        }
        override fun onPermissionRequest(request: PermissionRequest) = request.deny()
    }

    init { build(""); old()?.let { addView(it, LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.BOTTOM)) } } // client と chrome が用意できてから

    /** PDF の表示に必要な部品（Android System WebView）が古いときの案内。KuriTexWork は Chrome 128 相当以上が必要 */
    private fun old(): TextView? {
        val v = WebView.getCurrentWebViewPackage()?.versionName ?: return null
        if ((v.substringBefore('.').toIntOrNull() ?: return null) >= NEEDS) return null
        return TextView(act).apply {
            text = "PDF を表示するには「Android System WebView」の更新が必要です（今は $v）。ここを押すと Google Play が開きます。"
            textSize = 14f; setTextColor(0xFF683000.toInt()); setBackgroundColor(0xFFFFE4C4.toInt()); setPadding(act.dp(16), act.dp(10), act.dp(16), act.dp(10))
            setOnClickListener { try { act.startActivity(Intent(Intent.ACTION_VIEW, Uri.parse("https://play.google.com/store/apps/details?id=com.google.android.webview"))) } catch (_: ActivityNotFoundException) { } }
        }
    }

    private fun asset(path: String): WebResourceResponse {
        if (!path.startsWith("/ktw/") || ".." in path) return deny(404)
        return try {
            WebResourceResponse(MIME[path.substringAfterLast('.')] ?: "application/octet-stream", if (path.substringAfterLast('.') in TEXT) "utf-8" else null, 200, "OK",
                mapOf("Cache-Control" to "no-cache", "X-Content-Type-Options" to "nosniff"), act.assets.open(path.removePrefix("/")))
        } catch (_: IOException) { deny(404) }
    }
    private fun deny(code: Int) = WebResourceResponse("text/plain", "utf-8", code, "Denied", emptyMap(), ByteArrayInputStream(ByteArray(0)))

    companion object {
        const val HOST = "appassets.androidplatform.net" // Google が組み込み用に確保している、外部には存在しないドメイン。変えると保存済みの PDF と鍵が見えなくなる
        const val HOME = "https://$HOST/ktw/index.html"
        private const val NEEDS = 128
        private val GITHUB = setOf("raw.githubusercontent.com", "api.github.com")
        private val WORK = Regex("[a-z0-9_-]+")
        private val TEXT = setOf("html", "js", "mjs", "css", "json", "svg", "txt")
        private val MIME = mapOf("html" to "text/html", "js" to "text/javascript", "mjs" to "text/javascript", "css" to "text/css", "json" to "application/json", "png" to "image/png", "gif" to "image/gif",
            "svg" to "image/svg+xml", "wasm" to "application/wasm", "ttf" to "font/ttf", "txt" to "text/plain")
    }
}
