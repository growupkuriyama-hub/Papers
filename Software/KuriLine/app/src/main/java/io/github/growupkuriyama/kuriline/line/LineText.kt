package io.github.growupkuriyama.kuriline.line

import java.nio.ByteBuffer
import java.nio.charset.CharacterCodingException
import java.nio.charset.Charset
import java.nio.charset.CodingErrorAction

/** 発言の種類。スタンプや写真は、LINE の書き出しに実体が入らないので「あったこと」だけが残る */
enum class Kind(val key: String, private vararg val marks: String) {
    TEXT("text"), STICKER("sticker", "[スタンプ]", "[Sticker]"), PHOTO("photo", "[写真]", "[Photo]"), VIDEO("video", "[動画]", "[Video]"), AUDIO("audio", "[ボイスメッセージ]", "[Voice message]"),
    FILE("file", "[ファイル]", "[File]"), ALBUM("album", "[アルバム]", "[Album]"), NOTE("note", "[ノート]", "[Notes]"), LOCATION("location", "[位置情報]", "[Location]"), CONTACT("contact", "[連絡先]", "[Contact]"),
    CALL("call", "☎"), UNSENT("unsent", "メッセージの送信を取り消しました"), SYSTEM("system");
    companion object {
        /** Android 版の LINE が書き出す、通話の記録。文の途中に「通話」がある普通の発言とは区別する */
        private val calls = Regex("""通話時間 [\d:]+|不在着信|通話をキャンセルしました。?|通話に応答がありませんでした。?""")
        fun of(name: String?, body: String): Kind = if (calls.matches(body)) CALL else entries.firstOrNull { k -> k.marks.any { body.startsWith(it) } || (k == UNSENT && body.endsWith("メッセージの送信を取り消しました")) } ?: if (name == null) SYSTEM else TEXT
        fun byKey(k: String) = entries.firstOrNull { it.key == k } ?: TEXT
    }
}

/** 書き出しに書かれている発言。[name] はそのときの表示名で、人を特定する印ではない */
data class Said(val day: String, val time: String, val name: String?, val kind: Kind, val body: String)
data class Talk(val title: String?, val said: List<Said>) { val names: List<String> get() = said.mapNotNull { it.name }.distinct() }

class LineFormatException(message: String) : Exception(message)

/** 公式LINE（スマホ版）の「トーク履歴を送信」で作られるテキストを読む。本文は一字も変えない */
object LineText {
    const val MAX_BYTES = 60_000_000
    private val title = Regex("""^\[LINE] ?(.+?) ?(?:との|の)トーク履歴$""")
    private val titleEn = Regex("""^\[LINE] (?:Chat history (?:with|in) )(.+)$""")
    private val day = Regex("""^(\d{4})/(\d{1,2})/(\d{1,2})\(.{1,3}\)$""")
    private val msg = Regex("""^(午前|午後)?(\d{1,2}):(\d{2})\t(.*)$""")
    private val pc = Regex("""^\d{4}\.\d{2}\.\d{2} \S+$""")

    fun decode(b: ByteArray): String {
        if (b.size > MAX_BYTES) throw LineFormatException("ファイルが大きすぎます（60MB まで）。")
        fun strict(c: Charset, from: Int = 0) = try { c.newDecoder().onMalformedInput(CodingErrorAction.REPORT).onUnmappableCharacter(CodingErrorAction.REPORT).decode(ByteBuffer.wrap(b, from, b.size - from)).toString() } catch (_: CharacterCodingException) { null }
        val s = when {
            b.size >= 3 && b[0] == 0xEF.toByte() && b[1] == 0xBB.toByte() && b[2] == 0xBF.toByte() -> strict(Charsets.UTF_8, 3)
            b.size >= 2 && b[0] == 0xFF.toByte() && b[1] == 0xFE.toByte() -> strict(Charsets.UTF_16LE, 2)
            b.size >= 2 && b[0] == 0xFE.toByte() && b[1] == 0xFF.toByte() -> strict(Charsets.UTF_16BE, 2)
            else -> strict(Charsets.UTF_8) ?: strict(Charset.forName("windows-31j"))
        }
        if (s == null || '\u0000' in s) throw LineFormatException("文字を読み取れませんでした。LINE の「トーク履歴を送信」で作ったファイルか、ご確認ください。")
        return s
    }

    fun parse(text: String): Talk {
        val lines = text.replace("\r\n", "\n").replace('\r', '\n').split('\n')
        val head = lines.take(3).firstNotNullOfOrNull { l -> (title.matchEntire(l.trim()) ?: titleEn.matchEntire(l.trim()))?.groupValues?.get(1) }
        val out = ArrayList<Said>(); var today: String? = null; var i = 0
        fun starts(l: String) = day.matches(l) || msg.matches(l)
        while (i < lines.size) {
            val l = lines[i]
            day.matchEntire(l)?.let { m -> val (y, mo, d) = m.destructured; today = "%s-%02d-%02d".format(y, mo.toInt(), d.toInt()) }
            val m = msg.matchEntire(l); i++
            if (m == null || today == null) continue
            val (half, h, min, rest) = m.destructured
            val hour = when (half) { "午後" -> h.toInt() % 12 + 12; "午前" -> h.toInt() % 12; else -> h.toInt() }
            val tab = rest.indexOf('\t')
            val name = if (tab > 0) rest.substring(0, tab) else null
            var body = if (tab >= 0) rest.substring(tab + 1) else rest
            // 続きの行を集める。空行の後に日付が来れば、その空行は区切り
            val more = ArrayList<String>(); var j = i
            if (body.startsWith("\"")) { // 改行を含む発言は " で囲まれる。閉じる " までが1つの発言
                while (j < lines.size && !msg.matches(lines[j])) { more += lines[j]; val end = lines[j].endsWith("\""); j++; if (end && (j >= lines.size || lines[j].isEmpty() || starts(lines[j]))) break }
                if (more.isNotEmpty() && more.last().endsWith("\"")) { body = (listOf(body.substring(1)) + more).joinToString("\n").dropLast(1); i = j; more.clear() } else { more.clear(); j = i }
            }
            if (j == i && lines.getOrNull(i - 1) === l) { // 囲みのない続き
                while (j < lines.size && !starts(lines[j])) more += lines[j++]
                while (more.isNotEmpty() && more.last().isEmpty()) more.removeAt(more.size - 1)
                if (more.isNotEmpty()) body += "\n" + more.joinToString("\n")
                i = j
            }
            out += Said(today!!, "%02d:%s".format(hour, min), name, Kind.of(name, body), body)
        }
        if (out.isEmpty()) throw LineFormatException(if (lines.any { pc.matches(it) }) "パソコン版の LINE で保存した形式には、まだ対応していません。スマホの LINE から送ってください。" else "LINE のトーク履歴として読める内容がありませんでした。")
        return Talk(head, out)
    }
}
