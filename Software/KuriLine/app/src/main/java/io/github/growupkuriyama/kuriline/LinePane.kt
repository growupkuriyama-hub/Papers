package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.app.AlertDialog
import android.content.Context
import android.content.pm.PackageManager
import android.graphics.Color
import android.text.InputFilter
import android.view.Gravity
import android.widget.*
import io.github.growupkuriyama.kuriline.data.Scope
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.data.Target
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
        button("🔄 全同期", "v0.4 で対応予定")
        button("👤 個別同期", "v0.2 で対応予定")
        button("📋 同期対象管理", "") { targets() }
        button("📚 トーク履歴", "v0.2 で対応予定")
        button("⚙️ 設定", "") { settings() }
        refresh()
    }

    fun refresh() { status.text = "最終同期: まだありません\n同期対象: ${store.targets().size} 件（登録だけの段階です。LINE の履歴はまだ取り込みません）" }

    private fun openLine() {
        val i = act.packageManager.getLaunchIntentForPackage("jp.naver.line.android")
        if (i != null) act.startActivity(i) else tell("LINE が見つかりません", "公式LINEアプリがこの端末に入っていないか、無効になっています。Google Play で入れてから、もう一度押してください。")
    }

    private fun targets() {
        val list = store.targets()
        AlertDialog.Builder(act).setTitle(if (list.isEmpty()) "同期対象（登録なし）" else "同期対象（${list.size} 件）")
            .apply { if (list.isNotEmpty()) setItems(list.map { "${it.name}\n${it.scope.label}" }.toTypedArray()) { _, n -> edit(list[n]) } else setMessage("名前はこの端末の中だけに保存し、どこにも送りません。塾の生徒さんや保護者の方は登録しないでください。") }
            .setPositiveButton("追加") { _, _ -> add() }.setNegativeButton("閉じる", null).show()
    }
    private fun add() {
        val e = EditText(act).apply { hint = "相手やトークの名前"; isSingleLine = true; filters = arrayOf(InputFilter.LengthFilter(100)) }
        AlertDialog.Builder(act).setTitle("同期対象を追加").setMessage("保存範囲は「端末のみ」で始まります。").setView(FrameLayout(act).apply { setPadding(dp(20), 0, dp(20), 0); addView(e) })
            .setPositiveButton("登録") { _, _ -> val n = e.text.toString().trim(); if (n.isNotEmpty()) { store.add(n, Scope.DEVICE); refresh() }; targets() }.setNegativeButton("やめる", null).show()
    }
    private fun edit(t: Target) {
        AlertDialog.Builder(act).setTitle(t.name).setSingleChoiceItems(Scope.entries.map { it.label }.toTypedArray(), t.scope.ordinal) { d, n -> store.setScope(t.id, Scope.entries[n]); d.dismiss(); targets() }
            .setPositiveButton("閉じる", null).setNegativeButton("対象から外す") { _, _ ->
                AlertDialog.Builder(act).setMessage("「${t.name}」を対象から外しますか？").setPositiveButton("外す") { _, _ -> store.remove(t.id); refresh(); targets() }.setNegativeButton("やめる", null).show()
            }.show()
    }

    private fun settings() {
        val b = LinearLayout(act).apply { orientation = LinearLayout.VERTICAL; setPadding(dp(20), dp(8), dp(20), 0) }
        b.addView(Switch(act).apply { text = "未読のトークは開かずに飛ばす"; textSize = 16f; isChecked = store.skipUnread; minHeight = dp(48); setOnCheckedChangeListener { _, v -> store.skipUnread = v } })
        b.addView(text("同期の機能ができたときに使う設定です。外部への転送は、まだ機能がなく、常にオフです。", 13f))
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

fun Context.dp(n: Int) = (n * resources.displayMetrics.density + .5f).toInt()
