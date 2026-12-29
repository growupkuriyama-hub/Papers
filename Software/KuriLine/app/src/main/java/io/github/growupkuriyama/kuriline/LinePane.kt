package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.app.AlertDialog
import android.app.DatePickerDialog
import android.content.Intent
import android.content.pm.PackageManager
import android.graphics.Color
import android.text.InputFilter
import android.view.Gravity
import android.widget.*
import io.github.growupkuriyama.kuriline.data.Filter
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.data.Target
import io.github.growupkuriyama.kuriline.sync.Share
import io.github.growupkuriyama.kuriline.update.hex
import org.json.JSONObject
import java.security.MessageDigest
import java.time.LocalDate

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
        button("🔄 全同期", "v0.3 以降で対応予定")
        button("📚 トーク履歴", "") { act.startActivity(Intent(act, HistoryActivity::class.java)) }
        button("☁️ GitHubへ同期", "") { SyncFlow(act) { refresh() }.start() }
        button("📋 同期対象管理", "") { targets() }
        button("⚙️ 設定", "") { settings() }
        refresh()
    }

    fun refresh() {
        val i = store.lastImport(); val held = store.count(Filter(held = true))
        status.text = "最後の取り込み: " + (i?.let { "${it.first.replace('T', ' ').take(16)}（追加 ${it.second.added} 件）" } ?: "まだありません") +
            "\n確認待ち: $held 件\nGitHub への同期: " + store.lastSync.ifEmpty { "まだありません" } + (if (store.dirty && store.lastSync.isNotEmpty()) "（未送信の変更あり）" else "") + "\n同期対象: ${store.targets().size} 件"
    }

    private fun guide() {
        AlertDialog.Builder(act).setTitle("履歴を取り込む").setMessage("1. LINE で、相手とのトークを開く\n2. 右上の「≡」→「設定」→「トーク履歴を送信」\n3. 送り先で KuriLine を選ぶ\n\n前に取り込んだ分は重複しません。相手に通知は届きません。写真やスタンプの中身は、LINE の書き出しに含まれません。\n\n送り先は、必ず KuriLine であることを確かめてください。")
            .setPositiveButton("LINEを開く") { _, _ -> openLine() }.setNeutralButton("保存したファイルから") { _, _ -> act.startActivity(Intent(act, ImportActivity::class.java).setAction(ImportActivity.PICK)) }.setNegativeButton("閉じる", null).show()
    }

    private fun openLine() {
        val i = act.packageManager.getLaunchIntentForPackage("jp.naver.line.android")
        if (i != null) act.startActivity(i) else tell("LINE が見つかりません", "公式LINEアプリがこの端末に入っていないか、無効になっています。Google Play で入れてから、もう一度押してください。")
    }

    private fun targets() {
        val list = store.targets()
        AlertDialog.Builder(act).setTitle(if (list.isEmpty()) "同期対象（登録なし）" else "同期対象（${list.size} 件）")
            .apply { if (list.isNotEmpty()) setItems(list.map { "${it.name}\n${it.share.label}" }.toTypedArray()) { _, n -> edit(list[n]) } else setMessage("履歴を取り込むと、ここに増えます。名前はこの端末の中だけに保存します。塾の生徒さんや保護者の方は登録しないでください。") }
            .setPositiveButton("追加") { _, _ -> add() }.setNegativeButton("閉じる", null).show()
    }
    private fun add() {
        val e = EditText(act).apply { hint = "相手やトークの名前"; isSingleLine = true; filters = arrayOf(InputFilter.LengthFilter(100)) }
        AlertDialog.Builder(act).setTitle("同期対象を追加").setMessage("「端末のみ」で始まります。").setView(act.column(e))
            .setPositiveButton("登録") { _, _ -> val n = e.text.toString().trim(); if (n.isNotEmpty()) { store.add(n); refresh() }; targets() }.setNegativeButton("やめる", null).show()
    }
    private fun edit(t: Target) {
        AlertDialog.Builder(act).setTitle(t.name).setItems(arrayOf("GitHub へ送る範囲を決める\n今: ${t.share.label}" + (if (t.from != null) "、${t.from} から" else "") + (if (t.share != Share.DEVICE) if (t.real) "、実名" else "、仮名" else ""), "名前を変える（端末の中だけ）", "消す")) { _, n -> when (n) { 0 -> share(t); 1 -> rename(t); else -> delete(t) } }.setNegativeButton("戻る") { _, _ -> targets() }.show()
    }
    private fun rename(t: Target) {
        val e = EditText(act).apply { setText(t.name); isSingleLine = true }
        AlertDialog.Builder(act).setTitle("名前を変える").setView(act.column(e)).setPositiveButton("決定") { _, _ -> e.text.toString().trim().let { if (it.isNotEmpty()) store.update(t.id, name = it) }; targets() }.setNegativeButton("やめる", null).show()
    }
    /** 送る範囲。外へ出す設定にするときは、相手への配慮を確かめないと決定できない */
    private fun share(t: Target) {
        var from = t.from
        val group = RadioGroup(act); val radios = Share.entries.map { s -> RadioButton(act).apply { text = s.label; textSize = 16f; minHeight = act.dp(44); id = s.ordinal + 1 }.also { group.addView(it) } }; group.check(t.share.ordinal + 1)
        val real = CheckBox(act).apply { text = "相手の名前を実名で送る（外すと「相手1」のような仮名）"; isChecked = t.real }
        val day = Button(act).apply { isAllCaps = false; fun show() { text = if (from == null) "期間: すべて" else "期間: $from から" }; show()
            setOnClickListener { if (from != null) { from = null; show() } else { val n = LocalDate.now(); DatePickerDialog(act, { _, y, m, d -> from = LocalDate.of(y, m + 1, d).toString(); show() }, n.year, n.monthValue - 1, n.dayOfMonth).show() } } }
        val ok = CheckBox(act).apply { text = "塾の生徒さんや保護者の方との会話ではなく、相手の秘密や、知られたくない事情への配慮も済ませた" }
        val d = AlertDialog.Builder(act).setTitle("GitHub へ送る範囲").setView(ScrollView(act).apply { addView(act.column(group, real, day, ok, act.label("本文の中の名前は、仮名にしても置き換わりません。送りたくない発言は「トーク履歴」で1つずつ外せます。ここでは決めるだけで、まだ送りません。", 13f))) })
            .setPositiveButton("決定") { _, _ -> store.share(t.id, Share.entries[group.checkedRadioButtonId - 1], from, real.isChecked); refresh(); if (t.share != Share.DEVICE && radios[0].isChecked) stopped(t) else targets() }.setNegativeButton("やめる", null).show()
        fun gate() { d.getButton(AlertDialog.BUTTON_POSITIVE).isEnabled = radios[0].isChecked || ok.isChecked }
        group.setOnCheckedChangeListener { _, _ -> gate() }; ok.setOnCheckedChangeListener { _, _ -> gate() }; gate()
    }
    private fun stopped(t: Target) = AlertDialog.Builder(act).setTitle("これからは送りません").setMessage("すでに GitHub に送った分は、どうしますか？\n\n消しても、過去のコミットには残ることがあります。完全になくすには、リポジトリごと削除が必要です。").setPositiveButton("GitHub に残す") { _, _ -> targets() }
        .setNegativeButton("次の同期で消す") { _, _ -> store.forgetRemote(t); refresh(); targets() }.setCancelable(false).show()
    private fun delete(t: Target) {
        val sent = store.all().keys.any { it.startsWith("conversations/${t.anon}/") }
        val b = AlertDialog.Builder(act).setTitle("「${t.name}」を消しますか？").setMessage("登録と、端末に取り込んだ会話を消します。元に戻せません。LINE のトークはそのままです。" + if (sent) "\n\nGitHub に送った分をどうするかも選んでください。" else "").setNeutralButton("やめる", null)
        if (sent) b.setPositiveButton("端末だけ消す") { _, _ -> store.remove(t); refresh(); targets() }.setNegativeButton("GitHub からも消す") { _, _ -> store.forgetRemote(t); store.remove(t); refresh(); targets() }
        else b.setPositiveButton("消す") { _, _ -> store.remove(t); refresh(); targets() }
        b.show()
    }

    private fun settings() {
        val b = LinearLayout(act).apply { orientation = LinearLayout.VERTICAL; setPadding(dp(20), dp(8), dp(20), 0) }
        b.addView(Switch(act).apply { text = "未読のトークは開かずに飛ばす"; textSize = 16f; isChecked = store.skipUnread; minHeight = dp(48); setOnCheckedChangeListener { _, v -> store.skipUnread = v } })
        b.addView(text("「全同期」ができたときに使う設定です。", 13f))
        b.addView(Switch(act).apply { text = "取り込んだら、自動で GitHub へ同期"; textSize = 16f; isChecked = store.autoSync; minHeight = dp(48); setOnCheckedChangeListener { _, v -> store.autoSync = v } })
        b.addView(text("送るのは、「同期対象管理」で範囲を決めたトークだけです。", 13f))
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

