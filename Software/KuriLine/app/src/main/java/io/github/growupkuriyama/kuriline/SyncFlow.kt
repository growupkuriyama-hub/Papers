package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.app.AlertDialog
import android.content.Context
import android.content.Intent
import android.net.Uri
import android.text.InputType
import android.widget.EditText
import android.widget.ScrollView
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.sync.*
import java.time.LocalDateTime
import java.time.ZoneId
import java.time.format.DateTimeFormatter

/** 非公開リポジトリへの同期の画面。何を送るかを見せてから送る */
class SyncFlow(private val a: Activity, private val end: () -> Unit) {
    private val store = Store.of(a); private val vault = Vault(a)
    private class Plan(val active: List<Conversation>, val want: Map<String, String>, val gone: Set<String>)

    private fun plan(): Plan {
        val active = store.conversations(); val zone = ZoneId.systemDefault(); val files = HashMap<String, String>()
        active.forEach { files += Export.files(it, zone) }
        // 「端末のみ」に戻しただけのトークは GitHub に残るが、一覧からは外れる
        if (files.isNotEmpty() || "index.json" in store.all()) files["index.json"] = Export.index(active)
        return Plan(active, files, store.gone(files.keys, active))
    }

    fun start() {
        if (!vault.has) return key()
        Work.run(a, "送る内容をまとめています…", { plan() }, ::fail) { p ->
            if (p.want.isEmpty() && p.gone.isEmpty()) return@run a.tell("送るものがありません", "「同期対象管理」でトークを選び、送る範囲を決めてください。最初はどのトークも「端末のみ」です。", end)
            val lines = p.active.map { c -> val s = Export.chosen(c); val mine = c.speakers.filter { it.self }.map { it.id }.toSet(); "・${c.title}（GitHub では「${if (c.real) c.title else "トーク " + c.anon.takeLast(4)}」）\n　自分 ${s.count { it.speaker in mine }} 件、相手など ${s.count { it.speaker !in mine }} 件" + if (s.isEmpty()) "" else "、${s.first().day}〜${s.last().day}" }
            AlertDialog.Builder(a).setTitle("この内容を GitHub に送ります").setMessage("送り先: Research-Library/${GitHub.ROOT}（非公開）\n\n" + lines.joinToString("\n") + (if (p.gone.isNotEmpty()) "\n\nGitHub から消すファイル: ${p.gone.size}" else "") +
                "\n\n・このリポジトリを見られる AI は、本文を読めます\n・本文の中に出てくる名前や事情は、そのまま送られます\n・あとで GitHub から消しても、過去のコミットには残ることがあります\n・変わった分だけを送ります")
                .setPositiveButton("送る") { _, _ -> send(p) }.setNeutralButton("中身を見る") { _, _ -> sample(p) }.setNegativeButton("やめる") { _, _ -> end() }.setOnCancelListener { end() }.show()
        }
    }
    /** 取り込みのあとの自動の同期。範囲は、本人が前に決めたとおり */
    fun auto() = Work.run(a, "GitHub へ同期しています…", { push(plan()) }, ::fail) { result(it) }

    private fun sample(p: Plan) {
        val t = p.want.filterKeys { it.endsWith(".jsonl") }.values.flatMap { it.lines() }.filter { it.isNotEmpty() }
        AlertDialog.Builder(a).setTitle("送る中身（最後の ${minOf(30, t.size)} 件 / 全 ${t.size} 件）").setView(ScrollView(a).apply { addView(a.column(a.label(t.takeLast(30).joinToString("\n\n"), 12f))) }).setPositiveButton("戻る") { _, _ -> start() }.setOnCancelListener { start() }.show()
    }
    private fun send(p: Plan) = Work.run(a, "GitHub へ同期しています…", { push(p) }, ::fail) { result(it) }
    private fun push(p: Plan): Report {
        val token = vault.load() ?: run { vault.clear(); throw SyncException("保存した鍵を読めませんでした。もう一度登録してください。") }
        val r = PrivateSync(GitHub(token), GitHub.REPO, GitHub.ROOT, store).push(p.want, p.gone, mapOf("README.md" to Export.README))
        store.dirty = r.conflicts.isNotEmpty(); store.lastSync = LocalDateTime.now().format(DateTimeFormatter.ofPattern("yyyy-MM-dd HH:mm")) + if (r.conflicts.isEmpty()) "" else "（保留 ${r.conflicts.size}）"
        return r
    }
    private fun result(r: Report) = a.tell(if (r.conflicts.isEmpty()) "同期しました" else "一部を保留しました", (if (r.written + r.deleted == 0) "GitHub はすでに最新でした。" else "更新 ${r.written} ファイル、削除 ${r.deleted} ファイル。GitHub の内容と一致することを確かめました。") +
        if (r.conflicts.isEmpty()) "" else "\n\n次のファイルは、GitHub 側で変更か削除がされていたので、上書きしていません。\n" + r.conflicts.joinToString("\n") { "・$it" } + "\n\nClaude か ChatGPT に、この画面の文章を伝えてください。", end)
    private fun fail(m: String) = a.tell("同期できませんでした", "$m\n\n端末の記録は変えていません。続きは、次の同期で送ります。", end)

    fun key() {
        val e = EditText(a).apply { hint = "github_pat_…"; inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_PASSWORD; importantForAutofill = android.view.View.IMPORTANT_FOR_AUTOFILL_NO }
        val d = AlertDialog.Builder(a).setTitle("同期の鍵を登録").setView(ScrollView(a).apply { addView(a.column(a.label("1. 下の「鍵を作る」を押す\n2. Repository access で「Only select repositories」→ Research-Library だけを選ぶ\n3. 作って、出てきた文字列をここに貼る\n\n会話は Research-Library の KuriLine-Data フォルダーに入ります。KuriLine は、そのフォルダーの外を書き換えません。\n\n鍵はこの端末の中に暗号化して保存し、GitHub 以外には送りません。"), e)) })
            .setPositiveButton("登録する", null).setNeutralButton("鍵を作る", null).setNegativeButton(if (vault.has) "鍵を消す" else "やめる") { _, _ -> if (vault.has) { vault.clear(); a.tell("鍵を消しました", "GitHub 側でも取り消すと、確実です。", end) } else end() }.setOnCancelListener { end() }.show()
        d.getButton(AlertDialog.BUTTON_NEUTRAL).setOnClickListener { open("https://github.com/settings/personal-access-tokens/new?name=KuriLine%20Data&description=KuriLine&target_name=growupkuriyama-hub&expires_in=365&contents=write") }
        d.getButton(AlertDialog.BUTTON_POSITIVE).setOnClickListener {
            val t = e.text.toString().trim()
            // 伏せ字の欄に前の文字が残ると、次に貼った鍵と混ざる
            Work.run(a, "鍵を確認しています…", { GitHub.examine(t); vault.save(t) }, { m -> if ("貼って" in m || "正しくない" in m) e.setText(""); a.tell("この鍵は登録できません", m) }) { d.dismiss(); a.tell("鍵を登録しました", "Research-Library が非公開であることを確かめました。まだ何も送っていません。", end) }
        }
    }
    private fun open(u: String) { try { a.startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(u))) } catch (_: android.content.ActivityNotFoundException) { } }
    companion object { fun ready(c: Context) = Vault(c).has }
}
