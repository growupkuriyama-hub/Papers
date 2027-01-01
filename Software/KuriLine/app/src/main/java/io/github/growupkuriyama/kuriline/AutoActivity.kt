package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.app.AlertDialog
import android.content.*
import android.net.Uri
import android.os.Bundle
import android.provider.Settings
import android.view.View
import android.widget.*
import io.github.growupkuriyama.kuriline.auto.AutoPrefs
import io.github.growupkuriyama.kuriline.data.Store

/** 自動記録の試し用画面。オンにする前に、何を読むかを必ず見せる */
class AutoActivity : Activity() {
    private lateinit var p: AutoPrefs; private lateinit var store: Store; private lateinit var box: LinearLayout
    override fun onCreate(state: Bundle?) {
        super.onCreate(state); p = AutoPrefs(this); store = Store.of(this)
        box = column(); setContentView(ScrollView(this).apply { setBackgroundColor(0xFFFFFFFF.toInt()); addView(box) })
    }
    override fun onResume() { super.onResume(); draw() }

    private fun draw() {
        box.removeAllViews(); fun put(v: View) = box.addView(v, LinearLayout.LayoutParams(-1, -2))
        fun b(s: String, tap: () -> Unit) = put(Button(this).apply { text = s; isAllCaps = false; textSize = 15f; setOnClickListener { tap() } })
        put(label("自動記録", 20f)); put(label("読んだ発言は「仮」の印を付けて「トーク履歴」に並べ、GitHub にも送ります。原文を取り込むと、原文に置き換わります。LINE の操作はしません。\n", 14f))
        part("A. 届いた通知を読む", p.note, "LINE の通知から、届いたメッセージを記録します。\n\nAndroid の許可は「すべての通知を読む」という広いものですが、KuriLine は LINE 以外の通知を中身を見ずに捨てます。自分の発言は記録できません。", ::put, ::b)
        part("B. 開いたトークの画面を読む", p.screen, "KuriLine の「LINEを開く」から入って LINE を閉じるまでの間、開いたトークに見えている文字を記録します。自分の発言も入ります。\n\nAndroid の許可は「画面の内容を読む」「操作する」という強いものです。KuriLine が受け取るのは LINE の画面だけで、押す・入力するなどの操作は組み込んでいません。打ちかけの文字は読みません。\n\nLINE の規約で問題ないとは断言できません。", ::put, ::b)
        val all = store.autos(); put(label("\nたまった記録: ${all.size} 件（通知 ${all.count { it.source == "N" }}、画面 ${all.count { it.source == "S" }}）", 15f))
        val wait = store.settle(); if (wait.undated + wait.unknown > 0) put(label("このうち、履歴にまだ並べていないもの: 日付が分からない ${wait.undated} 件、誰の発言か分からない ${wait.unknown} 件", 13f))
        val cover = store.autoCover()
        for ((talk, s) in store.autoScores()) put(label("・$talk: ${s.total} 件のうち、原文と一致 ${s.right}\n　自分と相手が逆 ${s.swapped}、日付違い ${s.wrongDay}、途中で切れ ${s.cut}、原文にない ${s.missing}${cover[talk]?.let { (a, b) -> if (a > 0) "\n　画面で見た範囲の原文 $a 件のうち、記録できた $b 件" else "" }.orEmpty()}", 13f))
        if (all.isNotEmpty()) {
            put(label("原文との比較は、同じトークを「履歴を取り込む」で入れたあとに出ます。\n", 13f))
            b("記録を見る（新しい順に 100 件）") { AlertDialog.Builder(this).setTitle("記録").setView(ScrollView(this).apply { addView(column(label(all.takeLast(100).reversed().joinToString("\n\n") { a -> "${a.day ?: "日付不明"} ${a.time}　${a.talk}\n${if (a.self) "自分" else a.sender ?: "相手"}: ${a.body}${if (a.n > 1) "　×${a.n}" else ""}" }, 13f))) }).setPositiveButton("閉じる", null).show() }
            b("記録を全部消す") { AlertDialog.Builder(this).setMessage("自動でためた記録と、「仮」の発言を全部消しますか？次の同期で、GitHub の最新からも消えます。取り込んだ原文は消えません。").setPositiveButton("消す") { _, _ -> store.autoClear(); draw() }.setNegativeButton("やめる", null).show() }
        }
        b("画面の作りの報告をコピー") {
            val t = "KuriLine v${BuildConfig.VERSION_NAME}\n[通知] 許可 ${p.allowed(p.note)}\n${p.noteReport}\n[画面] 許可 ${p.allowed(p.screen)}\n${p.report}"
            AlertDialog.Builder(this).setTitle("報告（会話の文字は入っていません）").setView(ScrollView(this).apply { addView(column(label(t, 12f))) }).setPositiveButton("コピー") { _, _ -> getSystemService(ClipboardManager::class.java).setPrimaryClip(ClipData.newPlainText("KuriLine", t)) }.setNegativeButton("閉じる", null).show()
        }
        b("戻る") { finish() }
    }

    private fun part(name: String, x: ComponentName, about: String, put: (View) -> Unit, b: (String, () -> Unit) -> Unit) {
        val on = p.on(x); val ok = on && p.allowed(x)
        put(Switch(this).apply { text = name; textSize = 16f; minHeight = dp(52); isChecked = on; setOnClickListener {
            if (on) { p.set(x, false); draw() } else { isChecked = false; AlertDialog.Builder(this@AutoActivity).setTitle(name).setMessage(about).setPositiveButton("オンにする") { _, _ -> p.set(x, true); draw() }.setNegativeButton("やめる", null).show() }
        } })
        put(label(if (!on) "オフ\n" else if (ok) "✓ 動いています\n" else "あと少しです。Android の許可がまだありません。", 14f))
        if (on && !ok) {
            b("許可の画面を開く") { go(if (x == p.note) Intent(Settings.ACTION_NOTIFICATION_LISTENER_DETAIL_SETTINGS).putExtra(Settings.EXTRA_NOTIFICATION_LISTENER_COMPONENT_NAME, x.flattenToString()) else Intent(Settings.ACTION_ACCESSIBILITY_SETTINGS)) }
            b("「制限付き設定」と出て押せないとき") { tell("制限付き設定の解除", "一度「許可の画面」で押してみたあと、次の画面の右上「⋮」→「制限付き設定を許可」を押してください。そのあと、もう一度「許可の画面を開く」に戻ります。") { go(Intent(Settings.ACTION_APPLICATION_DETAILS_SETTINGS, Uri.parse("package:$packageName"))) } }
        }
    }
    private fun go(i: Intent) { try { startActivity(i) } catch (_: ActivityNotFoundException) { startActivity(Intent(Settings.ACTION_SETTINGS)) } }
}
