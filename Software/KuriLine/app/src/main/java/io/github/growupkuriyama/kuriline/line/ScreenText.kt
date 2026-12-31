package io.github.growupkuriyama.kuriline.line

import java.time.LocalDate

/** 画面に見えている部品1つ。位置は画面の座標 */
data class Node(val text: String, val id: String, val cls: String, val l: Int, val t: Int, val r: Int, val b: Int, val editable: Boolean = false)
/** 画面から読めた発言。[day] は、画面に日付が出ていなければ null */
data class Seen(val day: String?, val time: String, val self: Boolean, val sender: String?, val body: String)
data class Screen(val talk: String, val seen: List<Seen>, val unsure: Int)

/**
 * LINE のトーク画面に見えている文字から、発言を読み取る。
 * 画面の部品名は公開されていないので、位置関係で判断する。時刻が吹き出しの左にあれば自分、右にあれば相手。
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
        val names = inside.filter { "sender" in it.id || "user_name" in it.id }
        val used = (times.map { it.first } + days.map { it.first } + names).toSet()
        var unsure = 0; val out = ArrayList<Pair<Int, Seen>>()
        val words = inside.filter { it !in used && !read.matches(it.text.trim()) && "Button" !in it.cls && "Image" !in it.cls }
        for (m in words) {
            if (words.any { o -> o !== m && o.text == m.text && o.l >= m.l && o.t >= m.t && o.r <= m.r && o.b <= m.b && (o.l != m.l || o.t != m.t || o.r != m.r || o.b != m.b) }) continue // 同じ文字を持つ外側の入れ物
            val near = times.filter { (t, _) -> t.t >= m.t - h / 100 && t.b <= m.b + h * 3 / 100 && (t.r <= m.l + 4 || t.l >= m.r - 4) }.minByOrNull { (t, _) -> kotlin.math.abs(t.b - m.b) + if (t.r <= m.l + 4) m.l - t.r else t.l - m.r }
            if (near == null) { unsure++; continue }
            val self = near.first.r <= m.l + 4
            out += m.t to Seen(days.lastOrNull { it.first.b <= m.t }?.second, near.second, self, if (self) null else names.filter { it.b <= m.t + 4 && it.b > m.t - h / 10 }.maxByOrNull { it.b }?.text, m.text)
        }
        return Screen(title.text.replace(Regex(""" ?[(（]\d+[)）]$"""), "").trim(), out.sortedBy { it.first }.map { it.second }, unsure)
    }

    /** 開発者に見せる「画面の作り」。文字そのものは入れず、部品名、位置、長さの目安だけにする */
    fun shape(all: List<Node>, today: LocalDate, w: Int, h: Int): String = all.filter { it.editable || it.text.isNotBlank() }.map { n ->
        val kind = when { n.editable -> "入力欄"; time(n.text) != null -> "時刻"; read.matches(n.text.trim()) -> "既読"; day(n.text, today) != null -> "日付"; else -> "文字" + when (n.text.length) { in 0..5 -> "1-5"; in 6..20 -> "6-20"; else -> "21-" } }
        "${kind} ${n.id.ifEmpty { "-" }} ${n.cls.substringAfterLast('.')} 横${(n.l * 10 / w.coerceAtLeast(1))}-${(n.r * 10 / w.coerceAtLeast(1))} 縦${n.t * 10 / h.coerceAtLeast(1)}"
    }.groupingBy { it }.eachCount().entries.take(80).joinToString("\n") { "${it.key} ×${it.value}" }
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
}
