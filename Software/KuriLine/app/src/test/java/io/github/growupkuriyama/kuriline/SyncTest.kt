package io.github.growupkuriyama.kuriline

import io.github.growupkuriyama.kuriline.line.Kind
import io.github.growupkuriyama.kuriline.sync.*
import org.json.JSONArray
import org.json.JSONObject
import org.junit.Assert.*
import org.junit.Test
import java.time.ZoneId

/** GitHub のまね。コミットごとに、ファイルの中身を覚える */
class FakeHub(var private: Any? = true) : Api {
    val commits = LinkedHashMap<String, Map<String, String>>(); val trees = HashMap<String, Map<String, String>>(); var head: String? = null; var writes = 0; var race: (() -> Unit)? = null; var failPatch = 0
    fun files() = (commits[head] ?: emptyMap()).filterKeys { it.startsWith("D/") }.mapKeys { it.key.removePrefix("D/") }
    fun set(m: Map<String, String>) { val c = "c${commits.size}"; commits[c] = m.mapKeys { "D/" + it.key } + OUT; head = c }
    init { commits["c-first"] = OUT; head = "c-first" }
    fun outside() = commits[head]!!.filterKeys { !it.startsWith("D/") }
    override fun call(method: String, path: String, body: JSONObject?): Reply {
        val p = path.removePrefix("/repos/o/data"); if (method != "GET") writes++
        fun ok(j: JSONObject) = Reply(200, j)
        return when {
            p == "" -> ok(JSONObject().put("full_name", "o/data").apply { private?.let { put("private", it) } })
            p == "/git/ref/heads/main" -> head?.let { ok(JSONObject().put("object", JSONObject().put("sha", it))) } ?: Reply(409, JSONObject())
            p.startsWith("/git/trees/dir:") -> ok(JSONObject().put("tree", JSONArray(commits[p.removePrefix("/git/trees/dir:").substringBefore('?')]!!.filterKeys { it.startsWith("D/") }.map { JSONObject().put("path", it.key.removePrefix("D/")).put("type", "blob").put("sha", PrivateSync.blob(it.value)) })))
            p.startsWith("/git/trees/") -> { assertFalse("ほかのフォルダーの中まで取りに行かない", "recursive" in p); val c = p.removePrefix("/git/trees/"); ok(JSONObject().put("tree", JSONArray(commits[c]!!.keys.map { it.substringBefore('/') }.distinct().map { JSONObject().put("path", it).put("type", "tree").put("sha", "dir:$c") }))) }
            p.startsWith("/git/commits/") -> ok(JSONObject().put("tree", JSONObject().put("sha", "T" + p.removePrefix("/git/commits/"))))
            p == "/git/trees" -> { val m = LinkedHashMap(commits[body!!.getString("base_tree").drop(1)]!!); val a = body.getJSONArray("tree"); for (i in 0 until a.length()) a.getJSONObject(i).let { if (it.has("content")) m[it.getString("path")] = it.getString("content") else m.remove(it.getString("path")) }; val id = "t${trees.size}"; trees[id] = m; ok(JSONObject().put("sha", id)) }
            p == "/git/commits" -> { val id = "n${commits.size}"; commits[id] = trees[body!!.getString("tree")]!!; race?.let { race = null; it() }; ok(JSONObject().put("sha", id).also { parent[id] = body.getJSONArray("parents").getString(0) }) }
            p == "/git/refs/heads/main" -> { val c = body!!.getString("sha"); assertFalse(body.getBoolean("force")); if (failPatch-- > 0) Reply(500, JSONObject()) else if (parent[c] != head) Reply(422, JSONObject()) else { head = c; ok(JSONObject()) } }
            else -> throw AssertionError("$method $path")
        }
    }
    private val parent = HashMap<String, String>()
}
/** 触ってはいけない、ほかのフォルダー */
val OUT = mapOf("Me/SYNC.md" to "大事な記録", "papers/a" to "文献", "KuriLine-Data2/x" to "別物")
class Memory : Sent { val m = HashMap<String, String>(); override fun all() = HashMap(m); override fun put(path: String, sha: String) { m[path] = sha }; override fun remove(path: String) { m.remove(path) } }

class SyncTest {
    private val hub = FakeHub(); private val sent = Memory(); private val s = PrivateSync(hub, "o/data", "D", sent); private val seed = mapOf("README.md" to "説明")
    @Test fun `フォルダーがない所から始めて差分だけ送る`() {
        assertEquals(3, s.push(mapOf("a" to "1", "b" to "日本語"), emptySet(), seed).written); assertEquals(mapOf("README.md" to "説明", "a" to "1", "b" to "日本語"), hub.files())
        val w = hub.writes; assertEquals(Report(0, 0, 2, emptyList()), s.push(mapOf("a" to "1", "b" to "日本語"), emptySet(), seed)); assertEquals(w, hub.writes)
        assertEquals(1, s.push(mapOf("a" to "2", "b" to "日本語"), emptySet(), seed).written); assertEquals(OUT, hub.outside())
    }
    @Test fun `フォルダーの外には書けない`() { for (bad in listOf("../Me/SYNC.md", "/a", "a/../../b", "a//b", "")) { val w = hub.head; assertThrows(SyncException::class.java) { s.push(mapOf(bad to "x"), emptySet(), emptyMap()) }; assertEquals(w, hub.head) }; assertThrows(IllegalArgumentException::class.java) { PrivateSync(hub, "o/data", "Me/..", Memory()) }; assertEquals(OUT, hub.outside()) }
    @Test fun `公開か不明なら何も書かない`() { for (v in listOf(false, null, "true")) { val h = FakeHub(v); assertThrows(SyncException::class.java) { PrivateSync(h, "o/data", "D", Memory()).push(mapOf("a" to "1"), emptySet(), seed) }; assertEquals(0, h.writes) } }
    @Test fun `ほかの人の変更を上書きしない`() {
        s.push(mapOf("a" to "1", "b" to "1"), emptySet(), seed); hub.set(hub.files() + mapOf("a" to "AIが直した", "interpretations/x.md" to "解釈"))
        val r = s.push(mapOf("a" to "2", "b" to "2"), emptySet(), seed); assertEquals(listOf("a"), r.conflicts); assertEquals("AIが直した", hub.files()["a"]); assertEquals("2", hub.files()["b"]); assertEquals("解釈", hub.files()["interpretations/x.md"])
    }
    @Test fun `GitHubで消されたものを勝手に戻さない`() { s.push(mapOf("a" to "1"), emptySet(), seed); hub.set(hub.files() - "a"); assertEquals(listOf("a"), s.push(mapOf("a" to "2"), emptySet(), seed).conflicts); assertFalse("a" in hub.files()) }
    @Test fun `送る直前に割り込まれても両方残る`() { s.push(mapOf("a" to "1"), emptySet(), seed); hub.race = { hub.set(hub.files() + ("他" to "x")) }; s.push(mapOf("a" to "2"), emptySet(), seed); assertEquals("x", hub.files()["他"]); assertEquals("2", hub.files()["a"]) }
    @Test fun `失敗したら位置を進めず、やり直しで二重にならない`() {
        s.push(mapOf("a" to "1"), emptySet(), seed); val before = HashMap(sent.m); hub.failPatch = 1; assertThrows(SyncException::class.java) { s.push(mapOf("a" to "2"), emptySet(), seed) }; assertEquals(before, sent.m); assertEquals("1", hub.files()["a"])
        assertEquals(1, s.push(mapOf("a" to "2"), emptySet(), seed).written)
    }
    @Test fun `頼まれたものだけ消す`() { s.push(mapOf("a" to "1", "b" to "1"), emptySet(), seed); assertEquals(1, s.push(emptyMap(), setOf("a"), seed).deleted); assertEquals(OUT, hub.outside()); assertEquals(setOf("README.md", "b"), hub.files().keys) }

    private fun conv(share: Share, real: Boolean = false, from: String? = null) = Conversation("c-abcd1234", "架空 花子", share, from, real, listOf(Speaker("x", "栗山", true), Speaker("y", "架空 花子", false)),
        listOf(Line("m1", "2026-11-30", "10:00", "y", Kind.TEXT, "相手の\"話\"\n改行"), Line("m2", "2026-12-01", "10:01", "x", Kind.TEXT, "自分の話"), Line("m3", "2026-12-01", "10:02", null, Kind.UNSENT, "架空 花子がメッセージの送信を取り消しました")), "2026-12-30")
    private val tokyo = ZoneId.of("Asia/Tokyo")
    @Test fun `端末のみは何も出さない`() { assertTrue(Export.files(conv(Share.DEVICE), tokyo).isEmpty()); assertFalse("c-abcd" in Export.index(listOf(conv(Share.DEVICE)))) }
    @Test fun `自分だけなら相手の言葉も名前も出ない`() {
        val all = Export.files(conv(Share.MINE), tokyo).toString() + Export.index(listOf(conv(Share.MINE))); assertFalse("相手の" in all); assertFalse("花子" in all); assertTrue("自分の話" in all)
    }
    @Test fun `本人の発言を区別でき、正しいJSONになる`() {
        val f = Export.files(conv(Share.BOTH), tokyo); val a = JSONObject(f["conversations/c-abcd1234/messages/2026-11.jsonl"]!!.trim()); assertEquals("相手の\"話\"\n改行", a.getString("text")); assertFalse(a.getBoolean("is_self")); assertEquals("p1", a.getString("by")); assertEquals("2026-11-30T10:00:00+09:00", a.getString("at"))
        val b = f["conversations/c-abcd1234/messages/2026-12.jsonl"]!!.lines().filter { it.isNotEmpty() }.map { JSONObject(it) }; assertEquals("self", b[0].getString("by")); assertTrue(b[0].getBoolean("is_self")); assertTrue(b[1].isNull("by")); assertFalse("花子" in f.toString())
        assertFalse("花子" in f["conversations/c-abcd1234/conversation.json"]!!); assertTrue("架空 花子" in Export.files(conv(Share.BOTH, real = true), tokyo)["conversations/c-abcd1234/conversation.json"]!!); JSONObject(Export.index(listOf(conv(Share.BOTH)))); JSONObject(f["conversations/c-abcd1234/conversation.json"]!!)
    }
    @Test fun `仮の記録だけに印を付け、原文の行は変えない`() {
        val c = conv(Share.BOTH); val a = Export.files(c, tokyo); val b = Export.files(c.copy(lines = c.lines + Line("a1", "2026-12-02", "09:00", "y", Kind.TEXT, "仮の話", true)), tokyo); val m = "conversations/c-abcd1234/messages/2026-12.jsonl"
        assertTrue(b[m]!!.startsWith(a[m]!!)); assertFalse("source" in a[m]!!); assertEquals("auto", JSONObject(b[m]!!.trim().lines().last()).getString("source"))
        assertEquals(1, JSONObject(b["conversations/c-abcd1234/conversation.json"]!!).getInt("provisional")); assertFalse("provisional" in a["conversations/c-abcd1234/conversation.json"]!!)
    }
    @Test fun `期間の前は出さない`() = assertEquals(1, Export.chosen(conv(Share.MINE, from = "2026-12-01")).size)
}
