package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.app.AlertDialog
import android.content.ContentResolver
import android.content.Intent
import android.net.Uri
import android.os.Bundle
import io.github.growupkuriyama.kuriline.data.Imported
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.line.*
import io.github.growupkuriyama.kuriline.sync.Sender
import io.github.growupkuriyama.kuriline.sync.Share
import io.github.growupkuriyama.kuriline.sync.SyncJob
import java.io.ByteArrayOutputStream

/** LINE の「トーク履歴を送信」を受け取る。相手と自分がはっきりしていれば、何も尋ねずに取り込む */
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

    // ---------- 1. どのトークか。はっきりしていれば尋ねない ----------
    private fun pickTarget() {
        val all = store.targets(); val title = talk.title ?: "名前のないトーク"; val hit = all.filter { it.title != null && it.title == talk.title }
        if (hit.size == 1 && store.olds(hit[0].id).let { it.isEmpty() || Merge.overlaps(it, talk.said) == true }) return people(hit[0].id)
        if (hit.isEmpty()) {
            all.singleOrNull { it.title == null && it.name == talk.title }?.let { return people(it.id) } // 名前だけ登録してあったもの
            if (all.none { Merge.overlaps(store.olds(it.id), talk.said) == true }) return people(null)
        }
        // 題が同じなのに中身が重ならない（同名の別人かもしれない）、または題が違うのに中身が重なる（相手が名前を変えたかもしれない）
        val order = hit + all.filter { it !in hit }
        AlertDialog.Builder(this).setTitle("「$title」の履歴です。どれに入れますか？").setItems((listOf("＋ 別の人として、新しく登録") + order.map { it.name }).toTypedArray()) { _, n -> people(if (n == 0) null else order[n - 1].id) }
            .setNegativeButton("やめる") { _, _ -> finish() }.setOnCancelListener { finish() }.show()
    }
    // ---------- 2. 誰の発言か。題と前の答えから決められないときだけ尋ねる ----------
    private fun ask(done: (String?) -> Unit) {
        val names = talk.names; var at = -1
        AlertDialog.Builder(this).setTitle("あなたの発言は、どの名前ですか？").setSingleChoiceItems((names + "この中に自分はいない").toTypedArray(), at) { _, n -> at = n }
            .setPositiveButton("決定") { _, _ -> if (at < 0) ask(done) else done(names.getOrNull(at)) }.setNegativeButton("やめる") { _, _ -> finish() }.setOnCancelListener { finish() }.show()
    }
    /** [id] が null なら新しく登録する。途中でやめたときに空の登録を残さないよう、自分が決まってから作る */
    private fun people(id: String?) {
        val names = talk.names; if (names.isEmpty()) return stop("発言した人が、1人も書かれていませんでした。")
        if (id != null && store.names(id).isNotEmpty() && store.olds(id).isEmpty()) store.forgetGuess(id)
        val known = if (id == null) emptyMap() else store.names(id); val me = Merge.myName(talk, store.selfNames())
        if (id == null || known.isEmpty()) {
            fun go(self: String?) { val t = id ?: store.add(talk.title ?: "名前のないトーク", talk.title); names.forEach { store.person(t, it, it == self) }; finishImport(t) }
            return if (me != null || names == listOf(talk.title)) go(me) else ask(::go)
        }
        val new = names.firstOrNull { it !in known } ?: return finishImport(id)
        val ps = store.people(id)
        if (new == me && ps.none { it.self }) { store.person(id, new, true); return people(id) } // 前は相手しか話していなかった
        val guess = Merge.renamed(store.olds(id), talk.said, new); val order = ps.sortedByDescending { it.id == guess }
        AlertDialog.Builder(this).setTitle("「$new」は誰ですか？").setItems((order.map { (if (it.self) "自分" else "「${it.name}」") + "が名前を変えた" + if (it.id == guess) "（同じ発言あり）" else "" } + "新しく加わった人").toTypedArray()) { _, n ->
            if (n < order.size) store.alias(id, new, order[n].id) else store.person(id, new, false); people(id)
        }.setNegativeButton("やめる") { _, _ -> finish() }.setOnCancelListener { finish() }.show()
    }
    // ---------- 3. 取り込む ----------
    private fun finishImport(id: String) = Work.run(this, "照合しています…", { store.import(id, talk.said).also { store.update(id, title = talk.title); store.settle() } }, ::stop) { r: Imported ->
        val t = store.targets().first { it.id == id }
        val ps = store.people(id); val others = ps.filter { !it.self }
        val text = "自分: ${ps.find { it.self }?.name ?: "（発言なし）"}\n相手: ${others.take(3).joinToString("、") { it.name }.ifEmpty { "（発言なし）" }}${if (others.size > 3) " ほか${others.size - 3}人" else ""}\n\n追加: ${r.added} 件\nすでにあったもの: ${r.same} 件（重複して入れていません）" +
            (if (r.held > 0) "\n確認待ち: ${r.held} 件\n　取り消しか編集かもしれないので、保留しました。「トーク履歴」の「確認待ち」で選べます。" else "") + (if (r.missing > 0) "\n今回の履歴にないもの: ${r.missing} 件（端末の記録は残しています）" else "")
        val auto = store.dirty && t.share != Share.DEVICE && Sender.ready(this); if (auto) SyncJob.later(this, 2)
        AlertDialog.Builder(this).setTitle("取り込みました").setMessage(text + if (auto) "\n\nGitHub へは、自動で送ります。" else "").setPositiveButton("閉じる") { _, _ -> finish() }
            .setNeutralButton("履歴を見る") { _, _ -> startActivity(Intent(this, HistoryActivity::class.java).putExtra("target", id)); finish() }.setCancelable(false).show()
    }
    companion object { const val PICK = "io.github.growupkuriyama.kuriline.PICK" }
}
