package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.app.AlertDialog
import android.content.ContentResolver
import android.content.Intent
import android.net.Uri
import android.os.Bundle
import android.widget.EditText
import io.github.growupkuriyama.kuriline.data.Imported
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.line.*
import io.github.growupkuriyama.kuriline.sync.Share
import java.io.ByteArrayOutputStream

/** LINE の「トーク履歴を送信」を受け取る。2回目からは、相手がはっきりしていれば何も尋ねずに取り込む */
class ImportActivity : Activity() {
    private lateinit var store: Store
    private lateinit var talk: Talk

    override fun onCreate(state: Bundle?) {
        super.onCreate(state); store = Store.of(this)
        if (state != null) return finish() // 途中で作り直されたら、最初からやり直してもらう。取り込みは最後にまとめて行うので、中途半端には残らない
        if (intent.action == PICK) @Suppress("DEPRECATION") startActivityForResult(Intent(Intent.ACTION_OPEN_DOCUMENT).addCategory(Intent.CATEGORY_OPENABLE).setType("text/plain"), 1)
        else read(intent.getParcelableExtra(Intent.EXTRA_STREAM, Uri::class.java), intent.getStringExtra(Intent.EXTRA_TEXT))
    }
    @Deprecated("Deprecated in Java")
    override fun onActivityResult(q: Int, result: Int, data: Intent?) { val u = data?.data; if (result == RESULT_OK && u != null) read(u, null) else finish() }

    private fun stop(t: String) = tell("取り込めませんでした", "$t\n\n端末の記録は変えていません。") { finish() }

    private fun read(uri: Uri?, text: String?) = Work.run(this, "履歴を読んでいます…", {
        val s = when {
            uri != null -> {
                // ほかのアプリから渡された、読み取り許可つきのものだけを読む（file: や、このアプリ自身の中は読まない）
                if (uri.scheme != ContentResolver.SCHEME_CONTENT || uri.authority.orEmpty().startsWith(packageName)) throw LineFormatException("この受け渡し方には対応していません。")
                val out = ByteArrayOutputStream(); val b = ByteArray(65536)
                (contentResolver.openInputStream(uri) ?: throw LineFormatException("ファイルを開けませんでした。")).use { i -> while (true) { val n = i.read(b); if (n < 0) break; out.write(b, 0, n); if (out.size() > LineText.MAX_BYTES) throw LineFormatException("ファイルが大きすぎます（60MB まで）。") } }
                LineText.decode(out.toByteArray())
            }
            text != null -> text
            else -> throw LineFormatException("受け取ったものに、トーク履歴のファイルがありませんでした。")
        }
        LineText.parse(s)
    }, ::stop) { talk = it; pickTarget() }

    // ---------- 1. どのトークか ----------
    private fun pickTarget() {
        val all = store.targets(); val hit = all.filter { it.title != null && it.title == talk.title }
        if (hit.size == 1 && natural(hit[0].id)) return people(hit[0].id)
        val order = hit + all.filter { t -> t !in hit && t.title == null && t.name == talk.title } + all.filter { t -> t !in hit && !(t.title == null && t.name == talk.title) }
        val title = talk.title ?: "名前のないトーク"
        val items = listOf("＋ 新しいトークとして登録") + order.map { it.name + if (it.title != null) "（取り込み済み）" else "（登録だけ）" }
        AlertDialog.Builder(this).setTitle("「$title」の履歴です。どのトークに入れますか？").setItems(items.toTypedArray()) { _, n -> if (n == 0) name(title) else people(order[n - 1].id) }
            .setNegativeButton("やめる") { _, _ -> finish() }.setOnCancelListener { finish() }.show()
    }
    /** 表示名が同じでも、重なる時期に同じ発言が1つもなければ、別の人の可能性がある */
    private fun natural(id: String): Boolean {
        val old = store.olds(id); if (old.isEmpty()) return true
        val from = talk.said.first().day; val to = talk.said.last().day
        val over = old.filter { it.day in from..to && it.kind == Kind.TEXT }; if (over.isEmpty()) return false
        val now = talk.said.map { Triple(it.day, it.time, it.body) }.toHashSet()
        return over.count { Triple(it.day, it.time, it.body) in now } * 2 >= over.size
    }
    private fun name(title: String) {
        val e = EditText(this).apply { setText(title); isSingleLine = true }
        AlertDialog.Builder(this).setTitle("登録する名前").setMessage("端末の中だけで使う名前です。塾の生徒さんや保護者の方との会話は、取り込まないでください。").setView(column(e))
            .setPositiveButton("登録") { _, _ -> self(e.text.toString().trim().ifEmpty { title }) }.setNegativeButton("やめる") { _, _ -> finish() }.setOnCancelListener { finish() }.show()
    }
    // ---------- 2. 誰の発言か。自分を取り違えると全部が狂うので、最初は必ず本人に確かめる ----------
    private fun self(newName: String?, target: String? = null) {
        val names = talk.names; if (names.isEmpty()) return stop("発言した人が、1人も書かれていませんでした。")
        val known = store.selfNames(); var at = names.indexOfFirst { it in known }
        AlertDialog.Builder(this).setTitle("あなたの発言は、どの名前ですか？").setSingleChoiceItems((names + "この中に自分はいない").toTypedArray(), at) { _, n -> at = n }
            .setPositiveButton("決定") { _, _ ->
                if (at < 0) self(newName, target) else {
                    val id = target ?: store.add(newName!!, talk.title)
                    names.forEachIndexed { i, n -> store.person(id, n, i == at) }; finishImport(id)
                }
            }.setNegativeButton("やめる") { _, _ -> finish() }.setOnCancelListener { finish() }.show()
    }
    private fun people(id: String) {
        val known = store.names(id); if (known.isEmpty()) return self(null, id)
        val new = talk.names.firstOrNull { it !in known } ?: return finishImport(id)
        val ps = store.people(id); val guess = Merge.renamed(store.olds(id), talk.said, new)
        val order = ps.sortedByDescending { it.id == guess }
        AlertDialog.Builder(this).setTitle("「$new」は誰ですか？").setItems((order.map { (if (it.self) "自分" else "「${it.name}」") + "が名前を変えた" + if (it.id == guess) "（同じ発言あり）" else "" } + "新しく加わった人").toTypedArray()) { _, n ->
            if (n < order.size) store.alias(id, new, order[n].id) else store.person(id, new, false); people(id)
        }.setNegativeButton("やめる") { _, _ -> finish() }.setOnCancelListener { finish() }.show()
    }
    // ---------- 3. 取り込む ----------
    private fun finishImport(id: String) = Work.run(this, "照合しています…", { store.import(id, talk.said).also { store.update(id, title = talk.title) } }, ::stop) { r: Imported ->
        val t = store.targets().first { it.id == id }
        val text = "「${t.name}」\n追加: ${r.added} 件\nすでにあったもの: ${r.same} 件（重複して入れていません）" +
            (if (r.held > 0) "\n確認待ち: ${r.held} 件\n　取り消しか編集かもしれないので、保留しました。「トーク履歴」の「確認待ち」で選べます。" else "") + (if (r.missing > 0) "\n今回の履歴にないもの: ${r.missing} 件（端末の記録は残しています）" else "")
        val auto = store.autoSync && t.share != Share.DEVICE && r.added > 0 && SyncFlow.ready(this)
        AlertDialog.Builder(this).setTitle("取り込みました").setMessage(text).setPositiveButton("閉じる") { _, _ -> if (auto) SyncFlow(this) { finish() }.let { if (store.wasSent(t.anon)) it.auto() else it.start() } else finish() }
            .setNeutralButton("履歴を見る") { _, _ -> startActivity(Intent(this, HistoryActivity::class.java).putExtra("target", id)); finish() }.setCancelable(false).show()
    }
    companion object { const val PICK = "io.github.growupkuriyama.kuriline.PICK" }
}
