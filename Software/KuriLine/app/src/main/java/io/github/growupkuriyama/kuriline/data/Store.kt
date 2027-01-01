package io.github.growupkuriyama.kuriline.data

import android.content.ContentValues
import android.content.Context
import android.database.Cursor
import android.database.sqlite.SQLiteDatabase
import android.database.sqlite.SQLiteOpenHelper
import io.github.growupkuriyama.kuriline.line.*
import io.github.growupkuriyama.kuriline.sync.*
import java.security.MessageDigest
import java.time.LocalDate
import java.time.LocalDateTime
import java.time.temporal.ChronoUnit
import java.util.UUID

/** 登録したトーク。[id] は表示名と無関係な、端末内だけの識別子。[anon] は外へ出すときの識別子 */
data class Target(val id: String, val name: String, val title: String?, val share: Share, val from: String?, val real: Boolean, val anon: String)
data class Person(val id: String, val target: String, val name: String, val self: Boolean)
data class Msg(val id: String, val target: String, val day: String, val time: String, val person: String?, val kind: Kind, val body: String, val state: Int, val excluded: Boolean, val prov: Boolean = false)
data class Imported(val added: Int, val same: Int, val held: Int, val missing: Int)
data class Filter(val target: String? = null, val person: String? = null, val self: Boolean? = null, val word: String = "", val from: String? = null, val to: String? = null, val held: Boolean = false, val newest: Boolean = true)

/** 端末内だけに置く登録内容、会話、設定。版を上げても消さない。表を変えるときは onUpgrade と移行の試験を必ず足す */
class Store private constructor(private val app: Context) : SQLiteOpenHelper(app, "kuriline.db", null, 6), Sent {
    private val prefs = app.getSharedPreferences("settings", Context.MODE_PRIVATE)

    var skipUnread: Boolean
        get() = prefs.getBoolean("skip_unread", true) // 未読のトークを開くと既読になるため、既定では飛ばす
        set(v) = prefs.edit().putBoolean("skip_unread", v).apply()
    var autoSync: Boolean
        get() = prefs.getBoolean("auto_sync_2", true) // v0.4.0 から、自動で送るのが既定（2027-01-01 本人決定）
        set(v) = prefs.edit().putBoolean("auto_sync_2", v).apply()
    /** 裏で送った結果。画面に出す */
    var autoResult: String
        get() = prefs.getString("auto_result", "")!!
        set(v) = prefs.edit().putString("auto_result", v).apply()
    /** 「送らない」と決めたまま消したトークの題。また現れても、送らない側から始める */
    private var never: Set<String>
        get() = prefs.getStringSet("never", emptySet())!!
        set(v) = prefs.edit().putStringSet("never", v).apply()
    var lastSync: String
        get() = prefs.getString("last_sync", "")!!
        set(v) = prefs.edit().putString("last_sync", v).apply()
    /** 送る中身が、最後の同期のあとで変わったか */
    var dirty: Boolean
        get() = prefs.getBoolean("dirty", false)
        set(v) = prefs.edit().putBoolean("dirty", v).apply()

    override fun onConfigure(db: SQLiteDatabase) = db.setForeignKeyConstraintsEnabled(true)
    override fun onCreate(db: SQLiteDatabase) { db.execSQL("CREATE TABLE targets(id TEXT PRIMARY KEY, name TEXT NOT NULL, scope TEXT NOT NULL, created INTEGER NOT NULL)"); onUpgrade(db, 1, 6) }
    override fun onUpgrade(db: SQLiteDatabase, old: Int, new: Int) {
        if (old < 2) { // v0.2.0。前の版の「選択した要約を同期」は機能がなかったので、どれも「端末のみ」から始める
            db.execSQL("ALTER TABLE targets ADD COLUMN title TEXT")
            db.execSQL("ALTER TABLE targets ADD COLUMN share TEXT NOT NULL DEFAULT 'DEVICE'")
            db.execSQL("ALTER TABLE targets ADD COLUMN share_from TEXT")
            db.execSQL("ALTER TABLE targets ADD COLUMN real INTEGER NOT NULL DEFAULT 0")
            db.execSQL("ALTER TABLE targets ADD COLUMN anon TEXT NOT NULL DEFAULT ''")
            db.execSQL("UPDATE targets SET anon = 'c-' || lower(hex(randomblob(8)))")
            db.execSQL("CREATE TABLE people(id TEXT PRIMARY KEY, target TEXT NOT NULL REFERENCES targets(id) ON DELETE CASCADE, name TEXT NOT NULL, self INTEGER NOT NULL)")
            db.execSQL("CREATE TABLE names(target TEXT NOT NULL REFERENCES targets(id) ON DELETE CASCADE, name TEXT NOT NULL, person TEXT NOT NULL REFERENCES people(id) ON DELETE CASCADE, PRIMARY KEY(target, name))")
            db.execSQL("CREATE TABLE messages(id TEXT PRIMARY KEY, target TEXT NOT NULL REFERENCES targets(id) ON DELETE CASCADE, day TEXT NOT NULL, time TEXT NOT NULL, ord INTEGER NOT NULL, person TEXT, kind TEXT NOT NULL, body TEXT NOT NULL, state INTEGER NOT NULL DEFAULT 0, excluded INTEGER NOT NULL DEFAULT 0, import INTEGER NOT NULL)")
            db.execSQL("CREATE INDEX messages_when ON messages(target, day, time, ord)")
            db.execSQL("CREATE TABLE imports(id INTEGER PRIMARY KEY AUTOINCREMENT, target TEXT NOT NULL REFERENCES targets(id) ON DELETE CASCADE, at TEXT NOT NULL, added INTEGER NOT NULL, same INTEGER NOT NULL, held INTEGER NOT NULL, missing INTEGER NOT NULL)")
            db.execSQL("CREATE TABLE sent(path TEXT PRIMARY KEY, sha TEXT NOT NULL)")
            db.execSQL("CREATE TABLE gone(path TEXT PRIMARY KEY)") // GitHub からも消すと本人が決めたファイル
        }
        if (old < 3) db.execSQL("UPDATE targets SET share = 'BOTH', share_from = NULL") // v0.2.2。全員分を送るのが既定（2026-12-31 本人決定）。送る前の確認画面で外せる
        if (old in 2..3) { // v0.2.4。通話の記録が文章に入っていた。種類が食い違うと、次の取り込みで二重になるので、前の分も同じ規則で直す
            val fix = ArrayList<String>()
            db.rawQuery("SELECT id, person, body FROM messages WHERE kind = 'text' AND (body LIKE '通話%' OR body = '不在着信')", null).use { c -> while (c.moveToNext()) if (Kind.of(c.getString(1), c.getString(2)) == Kind.CALL) fix += c.getString(0) }
            if (fix.isNotEmpty()) dirty = true
            fix.forEach { db.execSQL("UPDATE messages SET kind = 'call' WHERE id = ?", arrayOf(it)) }
        }
        // v0.3.0。自動記録（試し用）。取り込んだ会話とは別に置き、外へ送らない
        if (old < 5) db.execSQL("CREATE TABLE auto(id INTEGER PRIMARY KEY AUTOINCREMENT, source TEXT NOT NULL, talk TEXT NOT NULL, day TEXT, time TEXT NOT NULL, sender TEXT, self INTEGER NOT NULL, body TEXT NOT NULL, n INTEGER NOT NULL, seen TEXT NOT NULL, at INTEGER NOT NULL)")
        if (old < 6) db.execSQL("ALTER TABLE messages ADD COLUMN prov INTEGER NOT NULL DEFAULT 0") // v0.4.0。自動記録から作った、仮の記録
    }

    private fun <T> list(sql: String, args: Array<String> = emptyArray(), f: (Cursor) -> T): List<T> = readableDatabase.rawQuery(sql, args).use { c -> buildList { while (c.moveToNext()) add(f(c)) } }
    private inline fun <T> tx(f: (SQLiteDatabase) -> T): T { val db = writableDatabase; db.beginTransaction(); try { val r = f(db); db.setTransactionSuccessful(); return r } finally { db.endTransaction() } }
    private fun newId(p: String) = p + "-" + UUID.randomUUID().toString().replace("-", "").take(16)

    // ---------- トークと人 ----------
    fun targets(): List<Target> = list("SELECT id, name, title, share, share_from, real, anon FROM targets ORDER BY created, id") { c -> Target(c.getString(0), c.getString(1), c.getString(2), Share.entries.find { it.name == c.getString(3) } ?: Share.DEVICE, c.getString(4), c.getInt(5) == 1, c.getString(6)) }
    fun add(name: String, title: String? = null): String { val id = UUID.randomUUID().toString(); writableDatabase.insertOrThrow("targets", null, ContentValues().apply { put("id", id); put("name", name); put("title", title); put("scope", "DEVICE"); put("share", if (title != null && title in never) "DEVICE" else "BOTH"); put("anon", newId("c")); put("created", System.currentTimeMillis()) }); return id }
    fun update(id: String, name: String? = null, title: String? = null) { writableDatabase.update("targets", ContentValues().apply { name?.let { put("name", it) }; title?.let { put("title", it) } }, "id=?", arrayOf(id)); if (name != null) dirty = true }
    fun share(id: String, s: Share) { if (s != Share.DEVICE) targets().find { it.id == id }?.title?.let { never = never - it }; writableDatabase.update("targets", ContentValues().apply { put("share", s.name) }, "id=?", arrayOf(id)); dirty = true }
    /** 端末から消す。GitHub に送ったものは、[forgetRemote] を先に呼ばない限り残る */
    fun remove(t: Target) = tx { db -> if (t.share == Share.DEVICE && t.title != null) never = never + t.title; db.delete("auto", "talk=?", arrayOf(t.title ?: t.name)); db.delete("sent", "path LIKE ? AND path NOT IN (SELECT path FROM gone)", arrayOf("conversations/${t.anon}/%")); db.delete("targets", "id=?", arrayOf(t.id)); dirty = true }
    /** 次の同期で、このトークを GitHub の最新の状態からも消す */
    fun forgetRemote(t: Target) = tx { db -> db.execSQL("INSERT OR IGNORE INTO gone SELECT path FROM sent WHERE path LIKE ?", arrayOf("conversations/${t.anon}/%")); dirty = true }

    fun people(target: String? = null): List<Person> = list("SELECT id, target, name, self FROM people" + (if (target != null) " WHERE target=?" else "") + " ORDER BY self DESC, rowid", if (target != null) arrayOf(target) else emptyArray()) { c -> Person(c.getString(0), c.getString(1), c.getString(2), c.getInt(3) == 1) }
    fun names(target: String): Map<String, String> = list("SELECT name, person FROM names WHERE target=?", arrayOf(target)) { it.getString(0) to it.getString(1) }.toMap()
    fun person(target: String, name: String, self: Boolean): String = tx { db ->
        val id = newId("p"); db.insertOrThrow("people", null, ContentValues().apply { put("id", id); put("target", target); put("name", name); put("self", if (self) 1 else 0) }); alias(target, name, id); id
    }
    fun setSelf(target: String, person: String?) = tx { db -> db.execSQL("UPDATE people SET self = (id = ?) WHERE target = ?", arrayOf(person ?: "", target)); dirty = true }
    /** 改名。前の名前で書かれた発言も同じ人のまま */
    fun alias(target: String, name: String, person: String) { writableDatabase.insertWithOnConflict("names", null, ContentValues().apply { put("target", target); put("name", name); put("person", person) }, SQLiteDatabase.CONFLICT_REPLACE); writableDatabase.update("people", ContentValues().apply { put("name", name) }, "id=?", arrayOf(person)) }
    /** 前に「自分」と決めた表示名。次に選ぶときの候補にだけ使う */
    fun selfNames(): Set<String> = list("SELECT n.name FROM names n JOIN people p ON p.id = n.person WHERE p.self = 1") { it.getString(0) }.toSet()

    // ---------- 会話 ----------
    fun olds(target: String): List<Old> = list("SELECT id, day, time, person, kind, body FROM messages WHERE target=? AND prov=0 ORDER BY day, time, ord", arrayOf(target)) { c -> Old(c.getString(0), c.getString(1), c.getString(2), c.getString(3), Kind.byKey(c.getString(4)), c.getString(5)) }
    /** 1回の取り込みは、全部入るか、何も入らないか */
    fun import(target: String, said: List<Said>): Imported {
        val who = names(target); val new = said.map { New(it.day, it.time, it.name?.let { n -> who.getValue(n) }, it.kind, it.body) }
        return tx { db ->
            val m = Merge.of(olds(target), new)
            val n = db.insertOrThrow("imports", null, ContentValues().apply { put("target", target); put("at", LocalDateTime.now().truncatedTo(ChronoUnit.SECONDS).toString()); put("added", m.added); put("same", m.same); put("held", m.held); put("missing", m.missing) })
            for (slots in m.groups.values) slots.forEachIndexed { i, s ->
                if (s.old != null) db.update("messages", ContentValues().apply { put("ord", i) }, "id=?", arrayOf(s.old))
                else new[s.new].let { x -> db.insertOrThrow("messages", null, ContentValues().apply { put("id", newId("m")); put("target", target); put("day", x.day); put("time", x.time); put("ord", i); put("person", x.person); put("kind", x.kind.key); put("body", x.body); put("state", if (s.hold) HOLD else OK); put("import", n) }) }
            }
            if (m.added > 0) dirty = true
            Imported(m.added, m.same, m.held, m.missing)
        }
    }
    fun search(f: Filter, limit: Int, offset: Int): List<Msg> {
        val (w, a) = where(f); val d = if (f.newest) "DESC" else "ASC"
        return list("SELECT m.id, m.target, m.day, m.time, m.person, m.kind, m.body, m.state, m.excluded, m.prov FROM messages m WHERE $w ORDER BY m.day $d, m.time $d, m.target, m.ord $d LIMIT $limit OFFSET $offset", a) { c ->
            Msg(c.getString(0), c.getString(1), c.getString(2), c.getString(3), c.getString(4), Kind.byKey(c.getString(5)), c.getString(6), c.getInt(7), c.getInt(8) == 1, c.getInt(9) == 1) }
    }
    fun count(f: Filter): Int { val (w, a) = where(f); return list("SELECT count(*) FROM messages m WHERE $w", a) { it.getInt(0) }[0] }
    private fun where(f: Filter): Pair<String, Array<String>> {
        val w = ArrayList<String>(); val a = ArrayList<String>(); w += "m.state = " + if (f.held) HOLD else OK
        f.target?.let { w += "m.target = ?"; a += it }; f.person?.let { w += "m.person = ?"; a += it }
        f.self?.let { w += "m.person IN (SELECT id FROM people WHERE self = ${if (it) 1 else 0})" }
        f.from?.let { w += "m.day >= ?"; a += it }; f.to?.let { w += "m.day <= ?"; a += it }
        f.word.trim().split(Regex("[\\s　]+")).filter { it.isNotEmpty() }.forEach { w += "m.body LIKE ? ESCAPE '\\'"; a += "%" + it.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_") + "%" }
        return w.joinToString(" AND ") to a.toTypedArray()
    }
    fun state(id: String, s: Int) { writableDatabase.update("messages", ContentValues().apply { put("state", s) }, "id=?", arrayOf(id)); dirty = true }
    fun exclude(id: String, v: Boolean) { writableDatabase.update("messages", ContentValues().apply { put("excluded", if (v) 1 else 0) }, "id=?", arrayOf(id)); dirty = true }
    fun wasSent(anon: String): Boolean = all().keys.any { it.startsWith("conversations/$anon/") }
    fun lastImport(): Pair<String, Imported>? = list("SELECT at, added, same, held, missing FROM imports ORDER BY id DESC LIMIT 1") { c -> c.getString(0) to Imported(c.getInt(1), c.getInt(2), c.getInt(3), c.getInt(4)) }.firstOrNull()

    // ---------- 自動記録 ----------
    /** 新しく入ったら true */
    fun autoNote(talk: String, sender: String, body: String, day: String, time: String, at: Long) = tx { db ->
        if (list("SELECT 1 FROM auto WHERE source='N' AND talk=? AND sender=? AND body=? AND at=$at", arrayOf(talk, sender, body)) { 1 }.isNotEmpty()) return@tx false
        db.execSQL("INSERT INTO auto(source, talk, day, time, sender, self, body, n, seen, at) VALUES('N',?,?,?,?,0,?,1,?,?)", arrayOf<Any?>(talk, day, time, sender, body, day, at)); true
    }
    /** 同じ画面を何度も読むので、同じ発言は増やさない。同じ分の同じ文は、同時に見えた数を覚える。日付はあとから分かれば埋める */
    fun autoSeen(talk: String, seen: List<Seen>, today: String): Boolean = tx { db ->
        var new = false
        for ((k, v) in seen.groupBy { it }) {
            val self = if (k.self) 1 else 0
            val row = list("SELECT id, day, n FROM auto WHERE source='S' AND talk=? AND time=? AND body=? AND self=$self AND (day=? OR day IS NULL OR ?='') AND seen=? ORDER BY day IS NULL, id", arrayOf(talk, k.time, k.body, k.day ?: "", k.day ?: "", today)) { Triple(it.getLong(0), it.getString(1), it.getInt(2)) }.firstOrNull()
            if (row == null || v.size > row.third || (row.second == null && k.day != null)) new = true
            if (row == null) db.execSQL("INSERT INTO auto(source, talk, day, time, sender, self, body, n, seen, at) VALUES('S',?,?,?,?,?,?,?,?,0)", arrayOf<Any?>(talk, k.day, k.time, k.sender, self, k.body, v.size, today))
            else if (v.size > row.third || (row.second == null && k.day != null)) db.execSQL("UPDATE auto SET n=?, day=? WHERE id=?", arrayOf<Any?>(maxOf(v.size, row.third), row.second ?: k.day, row.first))
        }
        new
    }
    fun autos(): List<Auto> = list("SELECT id, source, talk, day, time, sender, self, body, n, seen FROM auto ORDER BY id") { c -> Auto(c.getLong(0), c.getString(1), c.getString(2), c.getString(3), c.getString(4), c.getString(5), c.getInt(6) == 1, c.getString(7), c.getInt(8), c.getString(9)) }
    fun autoClear() { writableDatabase.delete("auto", null, null); settle() }
    /** 待っている記録。[undated] は日付が、[unknown] はどのトークの誰かが、まだ決まらないもの */
    data class Waiting(val undated: Int, val unknown: Int)
    /**
     * 自動記録から、履歴に並べる「仮の記録」を作り直す。原文が来た分は、ここで消える。
     * 仮の記録を「同期しない」にしてあれば、置き換わった原文にも引き継ぐ。
     */
    @Synchronized fun settle(): Waiting = tx { db ->
        var undated = 0; var unknown = 0; var changed = false; val keep = HashSet<String>()
        class Row(val id: String, val target: String, val day: String, val time: String, val person: String?, val body: String, val excluded: Boolean)
        val before = list("SELECT id, target, day, time, person, body, excluded FROM messages WHERE prov=1") { Row(it.getString(0), it.getString(1), it.getString(2), it.getString(3), it.getString(4), it.getString(5), it.getInt(6) == 1) }
        val have = before.groupBy { listOf(it.target, it.day, it.time, it.body) }.mapValues { it.value.toMutableList() }
        for (b in before) if (b.excluded) db.execSQL("UPDATE messages SET excluded=1 WHERE prov=0 AND target=? AND day=? AND time=? AND body=?", arrayOf(b.target, b.day, b.time, b.body))
        for ((talk, a) in autos().groupBy { it.talk }) {
            val hit = targets().filter { it.title == talk || (it.title == null && it.name == talk) }
            // 通知の題だけでは、1対1かグループか分からない。画面で見たトークだけを、新しく登録する。更新の前後の照合を待つ間は、登録を変えない
            if (hit.size > 1 || (hit.isEmpty() && (updating() || a.none { it.source == "S" && it.day != null }))) { unknown += a.size; continue }
            val t = hit.firstOrNull()?.id; val people = if (t == null) emptyList() else people(t); val p = Provisional.of(a, if (t == null) emptyList() else olds(t), people.find { it.self }?.id); undated += p.undated
            if (p.items.isEmpty()) continue
            val id = t ?: add(talk, talk); val names = HashMap(names(id)); var self = people.find { it.self }?.id; val others = people.filter { !it.self }.map { it.id }.toMutableList()
            val group = others.size > 1 || (t == null && p.items.any { it.sender != null && it.sender != talk })
            fun other(name: String) = person(id, name, false).also { names[name] = it; others += it }
            p.items.forEachIndexed { i, x ->
                val who = if (x.self) self ?: person(id, selfNames().firstOrNull() ?: "自分", true).also { self = it }
                    else if (x.sender != null) names[x.sender] ?: if (others.size == 1 && !group) others[0] else other(x.sender)
                    else if (group) null else others.firstOrNull() ?: other(talk)
                if (who == null) { unknown++; return@forEachIndexed }
                val old = have[listOf(id, x.day, x.time, x.body)]?.let { l -> (l.find { it.person == who } ?: l.find { it.person == null })?.also { l.remove(it) } }
                if (old != null) { keep += old.id; if (old.person != who) { db.execSQL("UPDATE messages SET person=? WHERE id=?", arrayOf(who, old.id)); changed = true } }
                else { db.insertOrThrow("messages", null, ContentValues().apply { put("id", newId("a")); put("target", id); put("day", x.day); put("time", x.time); put("ord", 100000 + i); put("person", who); put("kind", Kind.TEXT.key); put("body", x.body); put("state", OK); put("import", 0); put("prov", 1) }); changed = true }
            }
        }
        for (b in before) if (b.id !in keep) { db.delete("messages", "id=?", arrayOf(b.id)); changed = true }
        if (changed) dirty = true
        Waiting(undated, unknown)
    }
    private fun updating() = app.getSharedPreferences("growup", Context.MODE_PRIVATE).contains("before")
    /** 仮の記録だけで登録したトークに、初めて原文が来た。推測で付けた名前を捨て、原文の名前で始め直す */
    fun forgetGuess(target: String) = tx { db -> db.delete("people", "target=?", arrayOf(target)); db.execSQL("UPDATE messages SET person=NULL WHERE target=? AND prov=1", arrayOf(target)) }
    /** 画面で見た範囲の原文の数と、そのうち記録できた数 */
    fun autoCover(): Map<String, Pair<Int, Int>> { val ts = targets(); return autos().groupBy { it.talk }.mapNotNull { (talk, a) -> ts.singleOrNull { it.title == talk }?.let { talk to AutoCheck.cover(a, olds(it.id)) } }.toMap() }
    fun autoScores(): Map<String, Score> { val ts = targets(); return autos().groupBy { it.talk }.mapNotNull { (talk, a) -> ts.singleOrNull { it.title == talk }?.let { t -> talk to AutoCheck.of(a, olds(t.id), people(t.id).find { it.self }?.id) } }.toMap() }

    // ---------- 外へ出すもの ----------
    /** 保留と、除外した発言は、ここで外れる。[all] なら、送らないと決めたトークも返す */
    fun conversations(all: Boolean = false): List<Conversation> = targets().filter { all || it.share != Share.DEVICE }.map { t ->
        Conversation(t.anon, t.name, t.share, t.from, true, people(t.id).map { Speaker(it.id, it.name, it.self) },
            list("SELECT id, day, time, person, kind, body, prov FROM messages WHERE target=? AND state=$OK AND excluded=0 ORDER BY day, time, ord", arrayOf(t.id)) { c -> Line(c.getString(0), c.getString(1), c.getString(2), c.getString(3), Kind.byKey(c.getString(4)), c.getString(5), c.getInt(6) == 1) },
            list("SELECT max(at) FROM imports WHERE target=? AND added > 0", arrayOf(t.id)) { it.getString(0) ?: "" }[0].take(10))
    }
    override fun all(): Map<String, String> = list("SELECT path, sha FROM sent") { it.getString(0) to it.getString(1) }.toMap()
    override fun put(path: String, sha: String) { writableDatabase.insertWithOnConflict("sent", null, ContentValues().apply { put("path", path); put("sha", sha) }, SQLiteDatabase.CONFLICT_REPLACE); keep(path) }
    override fun remove(path: String) { writableDatabase.delete("sent", "path=?", arrayOf(path)); writableDatabase.delete("gone", "path=?", arrayOf(path)) }
    /** 消すと決めたもの。送る範囲を狭めて空になった月も含む。「端末のみ」に戻しただけのトークは、GitHub に残す */
    fun gone(want: Set<String>, active: List<Conversation>): Set<String> = (list("SELECT path FROM gone") { it.getString(0) } + all().keys.filter { p -> active.any { p.startsWith("conversations/${it.anon}/") } }).toSet() - want
    private fun keep(path: String) { writableDatabase.delete("gone", "path=?", arrayOf(path)) }

    /**
     * 更新の前後で中身が変わっていないかを比べるための要約値。名前そのものは残さない。
     * 前の版が計算した値と比べるので、式を変えない（v0.1.0 の書き方のまま）。
     */
    fun digest(): String = MessageDigest.getInstance("SHA-256").digest((list("SELECT id, name, scope FROM targets ORDER BY created, id") { "Target(id=${it.getString(0)}, name=${it.getString(1)}, scope=${it.getString(2)})" }.joinToString("\n") + "\n" + skipUnread).toByteArray()).joinToString("") { "%02x".format(it) }

    companion object {
        const val OK = 0; const val HOLD = 1; const val DROPPED = 2
        @Volatile private var one: Store? = null
        fun of(c: Context): Store = one ?: synchronized(this) { one ?: Store(c.applicationContext).also { one = it } }
        fun today(): String = LocalDate.now().toString()
    }
}
