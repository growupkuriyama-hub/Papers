package io.github.growupkuriyama.kuriline.sync

import org.json.JSONArray
import org.json.JSONObject
import java.security.MessageDigest

class SyncException(message: String) : Exception(message)
class Reply(val code: Int, val json: JSONObject)
fun interface Api { fun call(method: String, path: String, body: JSONObject?): Reply }
/** 最後に送ったときの、各ファイルの SHA。送信の成功を確かめてからだけ書く */
interface Sent { fun all(): Map<String, String>; fun put(path: String, sha: String); fun remove(path: String) }
data class Report(val written: Int, val deleted: Int, val same: Int, val conflicts: List<String>)

/** 非公開リポジトリの [root] フォルダーへの同期。渡されるパスは root の中の相対パスで、root の外は読み書きしない。通常のコミットだけを使い、ほかの人や AI の変更を上書きしない */
class PrivateSync(private val api: Api, private val repo: String, private val root: String, private val sent: Sent) {
    init { require(Regex("[A-Za-z0-9_-]+").matches(root)) }

    /** 書き込みのたびに、非公開であることを確かめる。確かめられなければ止める */
    fun check() {
        val r = api.call("GET", "/repos/$repo", null)
        when (r.code) {
            200 -> Unit
            401 -> throw SyncException("鍵が正しくないか、期限が切れています。新しい鍵を登録してください。")
            403, 404 -> throw SyncException("この鍵では ${repo.substringAfter('/')} が見えません。リポジトリがあるか、鍵を作るときにそれを選んだかをご確認ください。")
            else -> throw SyncException("GitHub に確認できませんでした（${r.code}）。何も送っていません。")
        }
        if (!r.json.optString("full_name").equals(repo, true)) throw SyncException("リポジトリの名前が変わっています。何も送っていません。")
        if (r.json.opt("private") != true) throw SyncException("${repo.substringAfter('/')} が非公開であることを確かめられません。何も送っていません。GitHub で Private になっているかをご確認ください。")
        if (r.json.optBoolean("archived")) throw SyncException("リポジトリが保管済みで、書き込めません。")
    }

    /**
     * [want] を送る。[gone] は、前に送ったが今は要らないファイル。[seed] は、まだないときだけ置く。
     * 前回送ったあとに GitHub 側で変わったファイルは触らず、conflicts で返す。
     */
    fun push(want: Map<String, String>, gone: Set<String>, seed: Map<String, String>): Report {
        check()
        repeat(4) {
            val head = head(); val tree = tree(head); val mine = sent.all()
            val conflicts = ArrayList<String>(); val put = LinkedHashMap<String, String>(); var same = 0
            for ((p, s) in want) { val now = tree[p]; val sha = blob(s); when { now == sha -> { sent.put(p, sha); same++ }; now == mine[p] -> put[p] = s; else -> conflicts += p } }
            for ((p, s) in seed) if (p !in tree) put[p] = s
            val del = ArrayList<String>()
            for (p in gone) { val now = tree[p]; if (now == null) sent.remove(p) else if (now == mine[p]) del += p else conflicts += p }
            if (put.isEmpty() && del.isEmpty()) return Report(0, 0, same, conflicts)
            if (commit(head, put, del)) return Report(put.size, del.size, same, conflicts)
        } // 送る直前にほかの変更が入ったら、最新を取り直してやり直す
        throw SyncException("ほかの更新と重なり続けています。少し待って、もう一度お試しください。")
    }

    private fun need(r: Reply, what: String): JSONObject { if (r.code !in 200..299) throw SyncException(if (r.code == 403 || r.code == 429) "GitHub に断られました（${r.code}）。鍵の権限（Contents の Read and write）か、回数の上限をご確認ください。" else "${what}できませんでした（${r.code}）。"); return r.json }

    private fun head(): String = need(api.call("GET", "/repos/$repo/git/ref/heads/main", null), "最新の状態を確認").getJSONObject("object").getString("sha")
    private fun list(sha: String, deep: Boolean): List<JSONObject> {
        val j = need(api.call("GET", "/repos/$repo/git/trees/$sha" + if (deep) "?recursive=1" else "", null), "ファイルの一覧を取得")
        if (j.optBoolean("truncated")) throw SyncException("GitHub 側のファイルが多すぎて、確認できませんでした。何も送っていません。")
        val a = j.getJSONArray("tree"); return (0 until a.length()).map { a.getJSONObject(it) }
    }
    /** [root] の中だけの一覧。ほかのフォルダーの中身は取りに行かない */
    private fun tree(head: String): Map<String, String> {
        val dir = list(head, false).firstOrNull { it.getString("path") == root } ?: return emptyMap()
        if (dir.getString("type") != "tree") throw SyncException("GitHub に、$root という名前の別のファイルがあります。何も送っていません。")
        return list(dir.getString("sha"), true).filter { it.getString("type") == "blob" }.associate { it.getString("path") to it.getString("sha") }
    }
    private fun full(p: String): String { if (!Regex("[A-Za-z0-9._/-]+").matches(p) || p.startsWith("/") || p.split('/').any { it.isEmpty() || it == "." || it == ".." }) throw SyncException("送り先の名前が正しくありません。何も送っていません。"); return "$root/$p" }
    private fun commit(head: String, put: Map<String, String>, del: List<String>): Boolean {
        val base = need(api.call("GET", "/repos/$repo/git/commits/$head", null), "最新の状態を確認").getJSONObject("tree").getString("sha")
        val e = JSONArray()
        for ((p, s) in put) e.put(JSONObject().put("path", full(p)).put("mode", "100644").put("type", "blob").put("content", s))
        for (p in del) e.put(JSONObject().put("path", full(p)).put("mode", "100644").put("type", "blob").put("sha", JSONObject.NULL))
        val t = need(api.call("POST", "/repos/$repo/git/trees", JSONObject().put("base_tree", base).put("tree", e)), "送る内容を用意").getString("sha")
        val c = need(api.call("POST", "/repos/$repo/git/commits", JSONObject().put("message", "KuriLine: 同期（更新 ${put.size}、削除 ${del.size}）").put("tree", t).put("parents", JSONArray().put(head))), "記録を作成").getString("sha")
        val r = api.call("PATCH", "/repos/$repo/git/refs/heads/main", JSONObject().put("sha", c).put("force", false))
        if (r.code == 409 || r.code == 422) return false
        need(r, "反映")
        // 反映されたことを読み直して確かめてから、同期した位置を進める
        val now = tree(c)
        for ((p, s) in put) if (now[p] != blob(s)) throw SyncException("送った内容と GitHub の内容が一致しません。もう一度お試しください。")
        for ((p, s) in put) sent.put(p, blob(s))
        del.forEach(sent::remove)
        return true
    }
    companion object {
        fun blob(s: String): String { val b = s.toByteArray(); return MessageDigest.getInstance("SHA-1").run { update("blob ${b.size}\u0000".toByteArray()); digest(b) }.joinToString("") { "%02x".format(it) } }
    }
}
