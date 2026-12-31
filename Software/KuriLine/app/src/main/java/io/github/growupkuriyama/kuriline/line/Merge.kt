package io.github.growupkuriyama.kuriline.line

/** すでに端末にある発言（保留や不採用にしたものも含む） */
data class Old(val id: String, val day: String, val time: String, val person: String?, val kind: Kind, val body: String)
/** 今回の履歴の発言。表示名は、人の識別子に置き換え済み */
data class New(val day: String, val time: String, val person: String?, val kind: Kind, val body: String)
/** 同じ分の中の並び。[old] か [new] のどちらか一方が入る。[hold] は本人の確認を待つもの */
data class Slot(val old: String?, val new: Int, val hold: Boolean)
data class Merged(val groups: Map<Pair<String, String>, List<Slot>>, val added: Int, val held: Int, val same: Int, val missing: Int)

/**
 * 重なった履歴を、発言の順番も含めて照合する。
 * LINE の時刻は分までなので、同じ分の中を最長共通部分列で突き合わせる。
 * 同じ分に同じ文を2回送った場合も、回数のとおりに残る。端末にあって今回ないものは、消さずに数えるだけ。
 */
object Merge {
    fun of(old: List<Old>, new: List<New>): Merged {
        val a = old.groupBy { it.day to it.time }; val b = new.indices.groupBy { new[it].day to new[it].time }
        val first = new.minOfOrNull { it.day + it.time } ?: ""; val last = new.maxOfOrNull { it.day + it.time } ?: ""
        val groups = LinkedHashMap<Pair<String, String>, List<Slot>>(); var added = 0; var held = 0; var same = 0
        for ((k, idx) in b) {
            val o = a[k] ?: emptyList(); val n = idx.size; val m = o.size
            fun eq(i: Int, j: Int) = new[idx[j]].let { o[i].person == it.person && o[i].kind == it.kind && o[i].body == it.body }
            val t = Array(m + 1) { IntArray(n + 1) }
            for (i in m - 1 downTo 0) for (j in n - 1 downTo 0) t[i][j] = if (eq(i, j)) t[i + 1][j + 1] + 1 else maxOf(t[i + 1][j], t[i][j + 1])
            val s = ArrayList<Slot>(); var i = 0; var j = 0
            // 同じ分に「前だけにある発言」と「今回だけにある発言」が両方あれば、取り消しや編集かもしれないので、足さずに確認を待つ
            val doubt = t[0][0] < m && t[0][0] < n
            while (i < m || j < n) when {
                i < m && j < n && eq(i, j) -> { s += Slot(o[i].id, -1, false); i++; j++; same++ }
                j >= n || (i < m && t[i + 1][j] >= t[i][j + 1]) -> { s += Slot(o[i].id, -1, false); i++ }
                else -> { s += Slot(null, idx[j], doubt); if (doubt) held++ else added++; j++ }
            }
            if (s.any { it.old == null }) groups[k] = s
        }
        val inRange = old.count { (it.day + it.time) in first..last }
        return Merged(groups, added, held, same, inRange - same)
    }

    /** 知らない表示名が、時刻と本文の一致から見て既にいる誰かの改名らしければ、その人を返す */
    fun renamed(old: List<Old>, said: List<Said>, name: String): String? {
        val by = old.filter { it.kind == Kind.TEXT && it.person != null }.associateBy({ Triple(it.day, it.time, it.body) }, { it.person })
        val hit = said.filter { it.name == name && it.kind == Kind.TEXT }.mapNotNull { by[Triple(it.day, it.time, it.body)] }.groupingBy { it }.eachCount()
        return hit.maxByOrNull { it.value }?.takeIf { it.value >= 2 }?.key
    }

    /** 同じ時期の同じ発言が半分以上あるか。比べられる発言がなければ null */
    fun overlaps(old: List<Old>, said: List<Said>): Boolean? {
        val from = said.first().day; val to = said.last().day
        val over = old.filter { it.day in from..to && it.kind == Kind.TEXT }; if (over.isEmpty()) return null
        val now = said.map { Triple(it.day, it.time, it.body) }.toHashSet()
        return over.count { Triple(it.day, it.time, it.body) in now } * 2 >= over.size
    }

    /**
     * 自分の表示名を、尋ねずに決められるときだけ返す。
     * 1対1の履歴の題は相手の名前なので、2人のうち題と違うほうが自分。前に自分と決めた名前も手がかりにする。手がかりが食い違えば null
     */
    fun myName(talk: Talk, known: Set<String>): String? {
        val c = HashSet<String>(); val names = talk.names
        names.filter { it in known && it != talk.title }.let { if (it.size > 1) return null; c += it }
        if (names.size == 2 && talk.title in names) c += names.first { it != talk.title }
        return c.singleOrNull()
    }
}
