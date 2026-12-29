package io.github.growupkuriyama.kuriline.update

import android.app.Activity
import android.app.AlertDialog
import android.app.PendingIntent
import android.content.ActivityNotFoundException
import android.content.BroadcastReceiver
import android.content.Context
import android.content.Intent
import android.content.pm.PackageInfo
import android.content.pm.PackageInstaller
import android.content.pm.PackageManager
import android.net.Uri
import android.os.Handler
import android.os.Looper
import android.provider.Settings
import android.text.format.Formatter
import android.util.Log
import android.widget.LinearLayout
import android.widget.ProgressBar
import android.widget.TextView
import io.github.growupkuriyama.kuriline.BuildConfig
import io.github.growupkuriyama.kuriline.data.Store
import java.io.File
import java.io.IOException
import java.security.MessageDigest
import java.util.concurrent.Executors

/** 「GrowUp🌱 バージョン更新」。確認 → 取得 → 検証 → Android 標準の確認画面、の順に進める */
class GrowUp(private val act: Activity, private val store: Store, private val busy: (Boolean) -> Unit) {
    private val io = Executors.newSingleThreadExecutor()
    private val ui = Handler(Looper.getMainLooper())
    private val prefs = act.getSharedPreferences("growup", Context.MODE_PRIVATE)
    private val channel = Channel(act.packageName, BuildConfig.TAG_PREFIX, BuildConfig.APK_PREFIX, BuildConfig.API, BuildConfig.DOWNLOAD)
    private val dir = File(act.cacheDir, "growup")
    private var running = false
    private var net: Net? = null
    private var dialog: AlertDialog? = null

    private val now: ApkFacts get() = facts(act.packageManager.getPackageInfo(act.packageName, PackageManager.PackageInfoFlags.of(SIGN)))!!

    // ---------- 画面からの入口 ----------
    fun start() {
        if (running) return
        run("新しい版を確認しています…", { ReleaseFinder(channel, net!!::text).find() }) { r ->
            when {
                r == null -> tell("まだ配布されている版がありません", "KuriLine の正式版が見つかりませんでした。\n今の版: v${BuildConfig.VERSION_NAME}")
                r.versionCode <= BuildConfig.VERSION_CODE -> tell("すでに最新版です", "今の版: v${BuildConfig.VERSION_NAME}")
                else -> offer(r)
            }
        }
    }

    private fun offer(r: ReleaseInfo) = show(AlertDialog.Builder(act).setTitle("新しい版があります")
        .setMessage("今の版: v${BuildConfig.VERSION_NAME}\n更新先: v${r.version}（${Formatter.formatShortFileSize(act, r.size)}）\n\n" + r.notes.joinToString("\n") { "・$it" } + "\n\n登録した内容、設定、PDF、読んだ位置はそのまま残ります。")
        .setPositiveButton("ダウンロードして更新") { _, _ -> fetch(r) }.setNegativeButton("あとで", null))

    private fun fetch(r: ReleaseInfo) {
        val apk = File(dir, r.apkName)
        run("ダウンロードしています…", {
            dir.mkdirs()
            if (act.cacheDir.usableSpace < r.size * 3 + 30_000_000) throw UpdateException("端末の空き容量が足りません。${Formatter.formatShortFileSize(act, r.size * 3 + 30_000_000)} ほど空けてから、もう一度お試しください。")
            net!!.download(r, apk) { n -> ui.post { bar?.progress = (n * 1000 / r.size).toInt() } }
            verify(apk, r)
        }, cancel = true) { ready(r) }
    }

    /** 権限があれば確認画面へ。なければ設定に案内し、戻ってきたら [resume] が続ける */
    private fun ready(r: ReleaseInfo) {
        save(r)
        if (act.packageManager.canRequestPackageInstalls()) return install(r)
        prefs.edit().putBoolean("waiting", true).apply()
        show(AlertDialog.Builder(act).setTitle("最初の1回だけ、許可が必要です")
            .setMessage("次の画面で「この提供元のアプリを許可」をオンにして、「戻る」でここへ戻ってください。続きから自動で再開します。")
            .setPositiveButton("設定を開く") { _, _ ->
                try { act.startActivity(Intent(Settings.ACTION_MANAGE_UNKNOWN_APP_SOURCES, Uri.parse("package:" + act.packageName))) }
                catch (e: ActivityNotFoundException) { tell("設定を開けませんでした", "端末の「設定」→「アプリ」→「KuriLine」→「不明なアプリのインストール」で許可してください。") }
            }
            .setNegativeButton("やめる") { _, _ -> forget(); tell("更新をやめました", "今の版 v${BuildConfig.VERSION_NAME} のままです。") }
            .setCancelable(false))
    }

    /** 画面が前に出るたびに呼ばれる */
    fun resume() {
        if (running || !prefs.getBoolean("waiting", false)) return
        val r = load() ?: return forget()
        if (act.packageManager.canRequestPackageInstalls()) { prefs.edit().putBoolean("waiting", false).apply(); dialog?.dismiss(); install(r) }
        else if (dialog?.isShowing != true) ready(r)
    }

    private fun install(r: ReleaseInfo) {
        val apk = File(dir, r.apkName)
        run("確認画面を準備しています…", {
            verify(apk, r)
            prefs.edit().putString("from", BuildConfig.VERSION_NAME).putLong("fromCode", BuildConfig.VERSION_CODE.toLong()).putString("before", store.digest()).commit()
            val pi = act.packageManager.packageInstaller
            pi.mySessions.forEach { try { pi.abandonSession(it.sessionId) } catch (_: Exception) { } }
            val p = PackageInstaller.SessionParams(PackageInstaller.SessionParams.MODE_FULL_INSTALL)
            p.setAppPackageName(act.packageName); p.setSize(r.size)
            p.setRequireUserAction(PackageInstaller.SessionParams.USER_ACTION_REQUIRED) // 必ず本人の承認を求める
            val id = pi.createSession(p)
            try {
                pi.openSession(id).use { s ->
                    val sha = MessageDigest.getInstance("SHA-256")
                    s.openWrite("base.apk", 0, r.size).use { out ->
                        apk.inputStream().use { i -> val b = ByteArray(65536); while (true) { val n = i.read(b); if (n < 0) break; out.write(b, 0, n); sha.update(b, 0, n) } }
                        s.fsync(out)
                    }
                    if (sha.digest().hex() != r.sha256) throw UpdateException("ファイルの検証（SHA-256）に失敗しました。")
                    listener = { st, msg -> ui.post { result(st, msg) } }
                    val back = PendingIntent.getBroadcast(act, id, Intent(act, InstallReceiver::class.java), PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_MUTABLE)
                    s.commit(back.intentSender)
                }
            } catch (e: Exception) { try { pi.abandonSession(id) } catch (_: Exception) { }; throw e }
        }) { }
    }

    private fun result(status: Int, msg: String?) {
        if (status == PackageInstaller.STATUS_SUCCESS) return
        forget()
        tell("更新しませんでした", when (status) {
            PackageInstaller.STATUS_FAILURE_ABORTED -> if (blocked(msg)) VERIFY_HELP else "確認画面で取り消されました。"
            PackageInstaller.STATUS_FAILURE_STORAGE -> "端末の空き容量が足りません。"
            PackageInstaller.STATUS_FAILURE_CONFLICT -> "署名か版が今のアプリと合いません。"
            PackageInstaller.STATUS_FAILURE_INVALID -> "ファイルが壊れているか、正しくありません。"
            PackageInstaller.STATUS_FAILURE_INCOMPATIBLE -> "この端末では使えない版です。"
            PackageInstaller.STATUS_FAILURE_BLOCKED -> VERIFY_HELP
            else -> if (blocked(msg)) VERIFY_HELP else "Android がインストールできませんでした（$status）。"
        } + KEEP)
    }
    private fun blocked(msg: String?) = msg?.contains("VERIFICATION", true) == true

    /** 起動時に、前回の更新がどうなったかを確かめて知らせる */
    fun report() {
        val from = prefs.getString("from", null) ?: return
        val r = load(); val before = prefs.getString("before", null)
        if (BuildConfig.VERSION_CODE > prefs.getLong("fromCode", Long.MAX_VALUE)) {
            forget()
            val kept = if (before == store.digest()) "登録した内容と設定が、更新前と同じであることを確認しました。" else "登録した内容か設定が、更新前と異なっています。「同期対象管理」と「設定」をご確認ください。"
            tell("更新できました🌱", "v$from から v${BuildConfig.VERSION_NAME} になりました。\n$kept\n\n" + (r?.notes?.joinToString("\n") { "・$it" } ?: ""))
        } else if (r != null && !prefs.getBoolean("waiting", false)) {
            forget(); tell("更新は完了していません", "もう一度「GrowUp🌱 バージョン更新」を押すと、やり直せます。$KEEP")
        }
    }

    fun close() { net?.cancelled = true; listener = null; dialog?.dismiss(); io.shutdown() }

    // ---------- 検証 ----------
    private fun verify(apk: File, r: ReleaseInfo) {
        if (!apk.exists() || apk.length() != r.size) throw UpdateException("ダウンロードしたファイルが見つかりません。もう一度お試しください。")
        val p = try { act.packageManager.getPackageArchiveInfo(apk.path, PackageManager.PackageInfoFlags.of(SIGN)) } catch (_: Exception) { null }
        ApkCheck.problem(facts(p), now, r)?.let { apk.delete(); throw UpdateException(it) }
    }

    private fun facts(p: PackageInfo?): ApkFacts? {
        val s = p?.signingInfo?.apkContentsSigners ?: return null
        return ApkFacts(p.packageName, p.longVersionCode, p.versionName, s.map { MessageDigest.getInstance("SHA-256").digest(it.toByteArray()).hex() }.toSet())
    }

    // ---------- 途中の状態。設定画面へ行っている間にアプリが終わっても続けられるように残す ----------
    private fun save(r: ReleaseInfo) = prefs.edit().putString("version", r.version.toString()).putLong("code", r.versionCode).putString("apk", r.apkName).putLong("size", r.size)
        .putString("sha", r.sha256).putString("notes", r.notes.joinToString("\n")).putString("url", r.apkUrl).apply()
    private fun load(): ReleaseInfo? {
        val v = Version.parse(prefs.getString("version", "")!!) ?: return null
        return ReleaseInfo(v, prefs.getLong("code", 0), prefs.getString("apk", "")!!, prefs.getLong("size", 0), prefs.getString("sha", "")!!, prefs.getString("notes", "")!!.lines(), prefs.getString("url", "")!!)
    }
    private fun forget() { prefs.edit().clear().apply(); dir.listFiles()?.forEach { it.delete() } }

    // ---------- 裏での作業と画面 ----------
    private var bar: ProgressBar? = null
    private fun <T> run(title: String, work: () -> T, cancel: Boolean = false, done: (T) -> Unit) {
        running = true; busy(true); val n = Net(); net = n
        val dp = act.resources.displayMetrics.density.toInt().coerceAtLeast(1)
        val b = ProgressBar(act, null, android.R.attr.progressBarStyleHorizontal).apply { max = 1000; isIndeterminate = !cancel }; bar = b
        show(AlertDialog.Builder(act).setTitle(title).setView(LinearLayout(act).apply { setPadding(24 * dp, 16 * dp, 24 * dp, 16 * dp); addView(b, LinearLayout.LayoutParams(-1, -2)) })
            .setCancelable(false).apply { if (cancel) setNegativeButton("やめる") { _, _ -> n.cancelled = true } })
        io.execute {
            val r = try { Result.success(work()) } catch (e: Exception) { Result.failure(e) }
            ui.post {
                running = false; busy(false)
                if (act.isDestroyed) return@post
                dialog?.dismiss()
                r.onSuccess(done).onFailure { e ->
                    forget()
                    Log.w("KuriLine", "GrowUp", e) // 通信先と例外の種類だけ。利用者の内容は含まない
                    tell(if (e.message == Net.CANCELLED) "更新をやめました" else "更新できませんでした", when (e) {
                        is UpdateException -> e.message!!
                        is IOException -> if (e.message?.contains("ENOSPC") == true) "端末の空き容量が足りません。" else "通信できませんでした。電波の状態を確かめて、もう一度お試しください。（${e.javaClass.simpleName}）"
                        else -> "予期しない問題が起きました（${e.javaClass.simpleName}）。"
                    } + KEEP)
                }
            }
        }
    }
    private fun tell(title: String, text: String) = show(AlertDialog.Builder(act).setTitle(title).setMessage(text).setPositiveButton("閉じる", null))
    private fun show(b: AlertDialog.Builder) { if (act.isFinishing || act.isDestroyed) return; dialog?.dismiss(); dialog = b.show().also { it.findViewById<TextView>(android.R.id.message)?.setTextIsSelectable(false) } }

    companion object {
        private const val SIGN = PackageManager.GET_SIGNING_CERTIFICATES.toLong()
        private val KEEP = "\n\n今の版 v${BuildConfig.VERSION_NAME} のまま、何も変えていません。"
        private const val VERIFY_HELP = "Android の「デベロッパーの確認」で止められた可能性があります。設定 → システム → 開発者向けオプション →「未確認のデベロッパーのアプリを許可」を「無期限」にしてから、もう一度お試しください。アプリの削除は不要です。"
        @Volatile var listener: ((Int, String?) -> Unit)? = null
    }
}

/** Android のインストーラーからの返事を受け取る */
class InstallReceiver : BroadcastReceiver() {
    override fun onReceive(context: Context, intent: Intent) {
        val status = intent.getIntExtra(PackageInstaller.EXTRA_STATUS, PackageInstaller.STATUS_FAILURE)
        if (status == PackageInstaller.STATUS_PENDING_USER_ACTION) {
            val confirm = intent.getParcelableExtra(Intent.EXTRA_INTENT, Intent::class.java) ?: return
            context.startActivity(confirm.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK))
        } else GrowUp.listener?.invoke(status, intent.getStringExtra(PackageInstaller.EXTRA_STATUS_MESSAGE))
    }
}
