package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.app.AlertDialog
import android.content.Intent
import android.content.pm.PackageManager
import android.graphics.Color
import android.view.Gravity
import android.widget.*
import io.github.growupkuriyama.kuriline.auto.AutoPrefs
import io.github.growupkuriyama.kuriline.data.Filter
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.update.hex
import org.json.JSONObject
import java.security.MessageDigest

/** 右タブ。公式LINEの起動と、同期の管理 */
class LinePane(private val act: Activity, private val store: Store) : ScrollView(act) {
    private val box = LinearLayout(act).apply { orientation = LinearLayout.VERTICAL; setPadding(dp(16), dp(12), dp(16), dp(24)) }
    private val status = text("", 14f)

    init {
        setBackgroundColor(Color.WHITE); addView(box)
        val notes = json("ktw/kuriline.json").getJSONArray("notes")
        box.addView(text("KuriLine v${BuildConfig.VERSION_NAME}　${notes.optString(0)}", 13f).apply { setBackgroundColor(0xFFEEF6EA.toInt()); setTextColor(0xFF234D17.toInt()); setPadding(dp(10), dp(6), dp(10), dp(6)) })
        box.addView(status.apply { setPadding(0, dp(12), 0, dp(8)) })
        button("💚 LINEを開く", "") { openLine() }
        button("👤 履歴を取り込む（1人ずつ）", "") { guide() }
        button("📚 トーク履歴", "") { act.startActivity(Intent(act, HistoryActivity::class.java)) }
        button("☁️ GitHubへ同期", "") { SyncFlow(act) { refresh() }.start() }
        button("🧪 自動記録", "") { act.startActivity(Intent(act, AutoActivity::class.java)) }
        button("⚙️ 設定", "") { settings() }
        refresh()
    }

    fun refresh() {
        val i = store.lastImport(); val held = store.count(Filter(held = true))
        status.text = "最後の取り込み: " + (i?.let { "${it.first.replace('T', ' ').take(16)}（追加 ${it.second.added} 件）" } ?: "まだありません") +
            "\n確認待ち: $held 件\nGitHub への同期: " + store.lastSync.ifEmpty { "まだありません" } + (if (store.dirty && store.lastSync.isNotEmpty()) "（未送信の変更あり）" else "") + store.autoResult.let { if (it.isEmpty()) "" else "\n自動の送信: $it" } + "\n登録したトーク: ${store.targets().size} 件"
    }

    private fun guide() {
        AlertDialog.Builder(act).setTitle("履歴を取り込む").setMessage("1. LINE で、相手とのトークを開く\n2. 右上の「≡」→「設定」→「トーク履歴を送信」\n3. 送り先で KuriLine を選ぶ\n\n前に取り込んだ分は重複しません。相手に通知は届きません。写真やスタンプの中身は、LINE の書き出しに含まれません。\n\n送り先は、必ず KuriLine であることを確かめてください。")
            .setPositiveButton("LINEを開く") { _, _ -> openLine() }.setNeutralButton("保存したファイルから") { _, _ -> act.startActivity(Intent(act, ImportActivity::class.java).setAction(ImportActivity.PICK)) }.setNegativeButton("閉じる", null).show()
    }

    private fun openLine() {
        val i = act.packageManager.getLaunchIntentForPackage("jp.naver.line.android")
        if (i != null) { AutoPrefs(act).let { if (it.on(it.screen) && it.allowed(it.screen)) it.session = true }; act.startActivity(i) } else tell("LINE が見つかりません", "公式LINEアプリがこの端末に入っていないか、無効になっています。Google Play で入れてから、もう一度押してください。")
    }

    private fun settings() {
        val b = LinearLayout(act).apply { orientation = LinearLayout.VERTICAL; setPadding(dp(20), dp(8), dp(20), 0) }
        b.addView(Switch(act).apply { text = "未読のトークは開かずに飛ばす"; textSize = 16f; isChecked = store.skipUnread; minHeight = dp(48); setOnCheckedChangeListener { _, v -> store.skipUnread = v } })
        b.addView(text("今は使っていない設定です。", 13f))
        b.addView(Switch(act).apply { text = "自動で GitHub へ送る"; textSize = 16f; isChecked = store.autoSync; minHeight = dp(48); setOnCheckedChangeListener { _, v -> store.autoSync = v } })
        b.addView(text("「GitHubへ同期」で一度送ったあと、取り込みや自動記録で増えた分を、数分から十数分おきに裏で送ります。新しく増えた相手も入ります。送らない人は「GitHubへ同期」でチェックを外してください。", 13f))
        b.addView(Button(act).apply { isAllCaps = false; text = if (SyncFlow.ready(act)) "同期の鍵（登録済み）" else "同期の鍵を登録"; setOnClickListener { SyncFlow(act) { refresh() }.key() } })
        val k = json("ktw/embed.json")
        val signer = act.packageManager.getPackageInfo(act.packageName, PackageManager.PackageInfoFlags.of(PackageManager.GET_SIGNING_CERTIFICATES.toLong())).signingInfo!!.apkContentsSigners[0]
        b.addView(text("\nKuriLine 本体: v${BuildConfig.VERSION_NAME}（${BuildConfig.VERSION_CODE}）" + (if (BuildConfig.TRIAL) "　試験用" else "") +
            "\n内包した KuriTexWork: v${k.getString("version")}（${k.getString("commit")}）\n署名の指紋: ${MessageDigest.getInstance("SHA-256").digest(signer.toByteArray()).hex().take(16)}…\n端末の自動バックアップ: 対象外", 14f))
        AlertDialog.Builder(act).setTitle("設定").setView(ScrollView(act).apply { addView(b) }).setPositiveButton("閉じる", null).show()
    }

    // ---------- 部品 ----------
    private fun button(label: String, later: String, tap: (() -> Unit)? = null) = box.addView(Button(act).apply {
        text = if (later.isEmpty()) label else "$label（$later）"; textSize = 17f; isAllCaps = false; gravity = Gravity.CENTER_VERTICAL or Gravity.START; setPadding(dp(16), 0, dp(12), 0)
        minHeight = dp(56); isEnabled = tap != null; if (tap != null) setOnClickListener { tap() }
    }, LinearLayout.LayoutParams(-1, -2))
    private fun text(s: String, sp: Float) = TextView(act).apply { text = s; textSize = sp; setTextColor(0xFF333333.toInt()) }
    private fun tell(t: String, m: String) { AlertDialog.Builder(act).setTitle(t).setMessage(m).setPositiveButton("閉じる", null).show() }
    private fun json(path: String) = JSONObject(act.assets.open(path).use { it.readBytes().toString(Charsets.UTF_8) })
    private fun dp(n: Int) = act.dp(n)
}

