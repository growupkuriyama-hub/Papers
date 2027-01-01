package io.github.growupkuriyama.kuriline.line

import java.time.LocalDate

/** 画面に見えている部品1つ。位置は画面の座標 */
data class Node(val text: String, val id: String, val cls: String, val l: Int, val t: Int, val r: Int, val b: Int, val editable: Boolean = false)
/** 画面から読めた発言。[day] は、画面に日付が出ていなければ null */
data class Seen(val day: String?, val time: String, val self: Boolean, val sender: String?, val body: String)
/** [parts] は、日付の区切りごとに分けた [seen] */
data class Screen(val talk: String, val seen: List<Seen>, val unsure: Int, val parts: List<List<Seen>> = listOf(seen))

/**
 * LINE のトーク画面に見えている文字から、発言を読み取る。
 * 発言の部品名（2027-01-01 に実機の報告で確認）があればそれだけを読み、なければ位置関係で判断する。時刻が吹き出しの左にあれば自分、右にあれば相手。
 */
object ScreenText {
    private val clock = Regex("""(午前|午後|AM|PM)? ?(\d{1,2}):(\d{2}) ?(AM|PM)?""")
    private val read = Regex("""既読 ?\d*""")
    private val date = Regex("""(?:(\d{4})[年./] ?)?(\d{1,2})[月./] ?(\d{1,2})日? ?[(（]?[月火水木金土日]?(?:曜日)?[)）]?""")

    private fun time(s: String): String? {
        val m = s.split('\n').map { it.trim() }.filter { !read.matches(it) }.singleOrNull()?.let(clock::matchEntire) ?: return null
        val half = m.groupValues[1] + m.groupValues[4]; val h = m.groupValues[2].toInt(); if (h > 23) return null
        return "%02d:%s".format(when (half) { "午後", "PM" -> h % 12 + 12; "午前", "AM" -> h % 12; else -> h }, m.groupValues[3])
    }
    fun day(s: String, today: LocalDate): LocalDate? = when (val x = s.trim()) {
        "今日" -> today; "昨日" -> today.minusDays(1)
        else -> date.matchEntire(x)?.takeIf { it.groupValues[1].isNotEmpty() || '月' in x || '(' in x || '（' in x }?.let { m ->
            try { val y = m.groupValues[1].toIntOrNull(); LocalDate.of(y ?: today.year, m.groupValues[2].toInt(), m.groupValues[3].toInt()).let { d -> if (y == null && d > today) d.minusYears(1) else d } } catch (_: java.time.DateTimeException) { null }
        }
    }

    /** トークの画面でなければ null。打ちかけの文字は読まない */
    fun parse(all: List<Node>, today: LocalDate, h: Int): Screen? {
        val input = all.filter { it.editable && it.t > h / 2 }.maxByOrNull { it.t } ?: return null
        val ns = all.filter { !it.editable && it.text.isNotBlank() && it.r > it.l && it.b > it.t }
        val head = ns.filter { it.b <= h * 17 / 100 && time(it.text) == null && "Button" !in it.cls && "Image" !in it.cls }
        val title = head.firstOrNull { "title" in it.id || "name" in it.id } ?: head.minByOrNull { it.l } ?: return null
        val inside = ns.filter { it.t >= title.b && it.b <= input.t + h / 50 }
        val times = inside.mapNotNull { n -> time(n.text)?.let { n to it } }; if (times.isEmpty()) return null
        val days = inside.mapNotNull { n -> day(n.text, today)?.let { n to it.toString() } }.sortedBy { it.first.t }
        // 返信の中に引用された発言。名前と本文が別の部品で付くが、新しい発言ではない
        val quotes = inside.filter { it.id == "chat_ui_content_text" }
        val names = inside.filter { n -> ("sender" in n.id || "user_name" in n.id) && quotes.none { q -> q.l < n.r && n.l < q.r && q.t >= n.t && q.t <= n.b + h * 3 / 100 } }
        val used = (times.map { it.first } + days.map { it.first } + names).toSet()
        var unsure = 0; val out = ArrayList<Pair<Int, Seen>>()
        val words = inside.filter { it !in used && !read.matches(it.text.trim()) && "Button" !in it.cls && "Image" !in it.cls }.let { w -> if (inside.any { it.id.startsWith("chat_ui_") }) w.filter { it.id == "chat_ui_message_text" } else w }
        for (m in words) {
            if (words.any { o -> o !== m && o.text == m.text && o.l >= m.l && o.t >= m.t && o.r <= m.r && o.b <= m.b && (o.l != m.l || o.t != m.t || o.r != m.r || o.b != m.b) }) continue // 同じ文字を持つ外側の入れ物
            val near = times.filter { (t, _) -> t.t >= m.t - h / 100 && t.b <= m.b + h * 3 / 100 && (t.r <= m.l + 4 || t.l >= m.r - 4) }.minByOrNull { (t, _) -> kotlin.math.abs(t.b - m.b) + if (t.r <= m.l + 4) m.l - t.r else t.l - m.r }
            if (near == null) { unsure++; continue }
            val self = near.first.r <= m.l + 4
            out += m.t to Seen(days.lastOrNull { it.first.b <= m.t }?.second, near.second, self, if (self) null else names.filter { it.b <= m.t + 4 && it.b > m.t - h / 10 }.maxByOrNull { it.b }?.text, m.text)
        }
        val sorted = out.sortedBy { it.first }
        return Screen(title.text.replace(Regex(""" ?[(（]\d+[)）]$"""), "").trim(), sorted.map { it.second }, unsure, sorted.groupBy { (t, _) -> days.count { it.first.b <= t } }.values.map { p -> p.map { it.second } })
    }

    /** 開発者に見せる「画面の作り」。文字そのものは入れず、部品名、位置、長さの目安だけにする */
    fun shape(all: List<Node>, today: LocalDate, w: Int, h: Int): String = all.filter { it.editable || it.text.isNotBlank() }.map { n ->
        val kind = when { n.editable -> "入力欄"; time(n.text) != null -> "時刻"; read.matches(n.text.trim()) -> "既読"; day(n.text, today) != null -> "日付"; else -> "文字" + when (n.text.length) { in 0..5 -> "1-5"; in 6..20 -> "6-20"; else -> "21-" } }
        "${kind} ${n.id.ifEmpty { "-" }} ${n.cls.substringAfterLast('.')} 横${(n.l * 10 / w.coerceAtLeast(1))}-${(n.r * 10 / w.coerceAtLeast(1))} 縦${n.t * 10 / h.coerceAtLeast(1)}"
    }.groupingBy { it }.eachCount().entries.take(80).joinToString("\n") { "${it.key} ×${it.value}" }
}

/**
 * LINE が画面を書き換えている途中に読むと、新しい発言に、前の発言の時刻が付いて見えることがある（2027-01-01 に実機で確認）。
 * 少し間をおいて、もう一度同じ組み合わせで見えた発言だけを通す。まだ来ていない時刻の発言も通さない。
 */
class Steady(private val wait: Long = 700) {
    private var first = HashMap<Seen, Long>(); private var talk = ""
    /** 確かめ待ちの発言がまだあるか */
    var pending = false; private set
    /** [ms] は経過時間、[now] は「2027-01-01」「15:12」のような今の日付と時刻 */
    fun add(s: Screen, ms: Long, now: Pair<String, String>): Screen {
        if (s.talk != talk) { first.clear(); talk = s.talk }
        val seen = HashMap<Seen, Long>(); s.seen.forEach { val k = it.copy(day = null); seen[k] = first[k] ?: ms }; first = seen
        fun ok(x: Seen) = ms - seen.getValue(x.copy(day = null)) >= wait
        fun real(x: Seen) = x.day == null || x.day + x.time <= now.first + now.second
        pending = s.seen.any { !ok(it) }
        val parts = s.parts.map { p -> p.filter { ok(it) && real(it) } }.filter { it.isNotEmpty() }
        return s.copy(seen = parts.flatten(), parts = parts)
    }
}

/**
 * 日付の区切りが画面に出ていない発言の日付を、前後の画面とのつながりから決める。
 * 同じ区切りの中に並んで見えた発言は同じ日なので、つなげておき、どれかの日付が分かれば全部に付ける。
 */
class DayChain {
    private class Group(var day: String?, val items: LinkedHashSet<Seen> = LinkedHashSet())
    private val at = HashMap<Seen, Group>(); private var talk = ""
    /** その画面の発言に日付を付けて返す。前に見た発言の日付が新しく分かれば、それも加える */
    fun add(s: Screen): List<Seen> {
        if (s.talk != talk || at.size > 5000) { at.clear(); talk = s.talk }
        val out = ArrayList<Seen>()
        for (part in s.parts) {
            val day = part.firstNotNullOfOrNull { it.day }; val keys = part.map { it.copy(day = null) }
            // 短い文は別の日の同じ時刻にもありうるので、つなぎには使わない
            val olds = keys.filter { it.body.length >= 6 }.mapNotNull { at[it] }.distinct()
            val known = (olds.mapNotNull { it.day } + listOfNotNull(day)).distinct()
            if (known.size > 1) { out += part; continue } // 食い違うときは、つながない
            val g = Group(known.firstOrNull())
            for (o in olds) { if (o.day == null && g.day != null) o.items.forEach { if (it !in keys) out += it.copy(day = g.day) }; g.items += o.items }
            g.items += keys; g.items.forEach { at[it] = g }; out += keys.map { it.copy(day = g.day) }
        }
        return out
    }
}

/** 自動でためた1件。[n] は、同じ分に同じ文がいくつ同時に見えたか */
data class Auto(val id: Long, val source: String, val talk: String, val day: String?, val time: String, val sender: String?, val self: Boolean, val body: String, val n: Int, val seenOn: String)
data class Score(val total: Int, val right: Int, val swapped: Int, val wrongDay: Int, val cut: Int, val missing: Int)

/** 書き出しの原文と比べて、自動記録の正しさを数える */
object AutoCheck {
    fun of(autos: List<Auto>, olds: List<Old>, me: String?): Score {
        val by = olds.groupBy { it.time }; var right = 0; var swapped = 0; var wrongDay = 0; var cut = 0; var missing = 0
        for (a in autos) {
            val same = by[a.time].orEmpty(); val exact = same.filter { it.body == a.body }
            val c = exact.ifEmpty { a.body.trimEnd('…', '.', ' ').let { x -> if (x.length >= 10 && x != a.body) same.filter { it.body.startsWith(x) } else emptyList() } }
            val d = c.filter { a.day == null && it.day <= a.seenOn || it.day == a.day }
            when { c.isEmpty() -> missing++; d.isEmpty() -> wrongDay++; d.none { (it.person == me) == a.self } -> swapped++; exact.isEmpty() -> cut++; else -> right++ }
        }
        return Score(autos.size, right, swapped, wrongDay, cut, missing)
    }
    /** 画面で見た範囲にある原文の文字の発言の数と、そのうち記録できた数。途中を飛ばして見た所も、範囲に入る */
    fun cover(autos: List<Auto>, olds: List<Old>): Pair<Int, Int> {
        val o = olds.filter { it.kind == Kind.TEXT }; val at = o.indices.groupBy { Triple(o[it].day, o[it].time, o[it].body) }; val all = HashSet<Int>(); val got = HashSet<Int>()
        autos.filter { it.source == "S" && it.day != null }.groupBy { it.seenOn }.values.forEach { v -> val hit = v.flatMap { a -> at[Triple(a.day!!, a.time, a.body)].orEmpty().take(a.n) }; if (hit.isNotEmpty()) { all += hit.min()..hit.max(); got += hit } }
        return all.size to got.size
    }
}
