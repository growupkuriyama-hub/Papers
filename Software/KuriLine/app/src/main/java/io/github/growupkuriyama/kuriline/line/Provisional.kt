package io.github.growupkuriyama.kuriline.line

/** 自動記録から作る「仮の記録」1件。原文が来たら消える。[nth] は、同じ分の同じ文の何番目か */
data class Prov(val day: String, val time: String, val self: Boolean, val sender: String?, val body: String, val nth: Int)
/** [undated] は、日付がまだ分からず、待っているもの */
data class Provs(val items: List<Prov>, val undated: Int)

/** 1つのトークの自動記録と原文から、まだ原文のない発言だけを残す。原文がある期間は、原文だけを信じる */
object Provisional {
    /** 中身のない知らせ。発言の文ではないので、発言として残さない */
    private val noise = Regex(""".*(スタンプ|写真|画像|動画|ボイスメッセージ|ファイル|アルバム|連絡先|位置情報|ギフト).{0,6}を?送信しました[。.]?|.*(着信中|不在着信|音声通話|ビデオ通話).*""")
    private fun minute(t: String) = t.take(2).toInt() * 60 + t.takeLast(2).toInt()
    /** 通知の文は途中で切れることがある */
    private fun like(short: String, full: String) = short == full || short.trimEnd('…', '.', ' ').let { it.length >= 10 && it != short && full.startsWith(it) }

    fun of(autos: List<Auto>, olds: List<Old>, me: String?): Provs {
        val first = olds.minOfOrNull { it.day + it.time } ?: "~"; val last = olds.maxOfOrNull { it.day + it.time } ?: ""
        val have = olds.groupingBy { Triple(it.day + it.time, it.person == me && me != null, it.body) }.eachCount(); val at = olds.groupBy { it.day }; val byTime = olds.groupBy { it.time }
        val screen = autos.filter { it.source == "S" }; val dated = screen.filter { it.day != null }
        val out = ArrayList<Prov>()
        fun put(day: String, a: Auto, n: Int) { val k = day + a.time; if (k >= first && k < last) return; for (i in (have[Triple(k, a.self, a.body)] ?: 0) until n) out += Prov(day, a.time, a.self, a.sender, a.body, i) }

        // 前の版で、書き換え途中の画面から、別の日の発言の時刻が付いてしまった写しを除く
        val times = olds.map { Triple(it.time, it.day, it.body) } + dated.map { Triple(it.time, it.day!!, it.body) }; val when1 = times.groupBy { it.first }
        fun clash(a: Auto) = when1[a.time].orEmpty().any { it.second != a.day && it.third != a.body }
        fun ghost(a: Auto) = a.body.length >= 6 && clash(a) && dated.any { it.day == a.day && it.self == a.self && it.body == a.body && it.time != a.time && !clash(it) }
        val shown = dated.filter { !ghost(it) }.groupBy { listOf(it.day, it.time, it.self, it.body) }.values.map { v -> v.first().copy(sender = v.firstNotNullOfOrNull { it.sender }, n = v.maxOf { it.n }) }
        shown.forEach { put(it.day!!, it, it.n) }

        val told = autos.filter { it.source == "N" && it.day != null && !noise.matches(it.body) }
        val lost = screen.filter { it.day == null }.filter { a -> byTime[a.time].orEmpty().none { it.body == a.body } && dated.none { it.time == a.time && it.self == a.self && it.body == a.body } }.distinctBy { Triple(it.time, it.self, it.body) }
        var undated = 0; val named = HashSet<Auto>()
        for (a in lost) { // 画面に日付がなくても、同じ発言の通知があれば、その日付を使う
            val n = told.filter { !a.self && it !in named && kotlin.math.abs(minute(it.time) - minute(a.time)) <= 1 && like(it.body, a.body) }
            if (n.size == 1) { named += n; put(n[0].day!!, a, a.n) } else undated++
        }
        for ((_, v) in told.filter { n -> n !in named && shown.none { !it.self && it.day == n.day && kotlin.math.abs(minute(it.time) - minute(n.time)) <= 1 && like(n.body, it.body) } && at[n.day].orEmpty().none { kotlin.math.abs(minute(it.time) - minute(n.time)) <= 1 && like(n.body, it.body) } }.groupBy { Triple(it.day, it.time, it.body) }) put(v[0].day!!, v[0], v.size)
        return Provs(out.sortedBy { it.day + it.time }, undated)
    }
}
