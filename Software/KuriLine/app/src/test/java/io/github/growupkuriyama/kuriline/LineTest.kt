package io.github.growupkuriyama.kuriline

import io.github.growupkuriyama.kuriline.line.*
import org.junit.Assert.*
import org.junit.Test
import java.time.LocalDate

/** すべて架空の会話 */
class LineTest {
    private val text = "[LINE] 架空 花子とのトーク履歴\n保存日時：2026/12/30 01:00\n\n2026/12/28(月)\n9:05\t架空 花子\tおはよう😀\n09:05\t栗山\tおはよう\n09:05\t栗山\tおはよう\n23:59\t架空 花子\t\"一行目\n\n三行目 10:00 に集合\"\n\n2026/12/29(火)\n00:00\t栗山\t[スタンプ]\n00:01\t架空 花子がメッセージの送信を取り消しました\n午後1:02\t栗山\t☎ 通話時間 0:07\n13:03\t架空 花子\t\"引用だけ\"\n13:04\t栗山\t囲みのない\n続き\n"
    @Test fun `書き出しを読む`() {
        val t = LineText.parse(text)
        assertEquals("架空 花子", t.title); assertEquals(listOf("架空 花子", "栗山"), t.names); assertEquals(9, t.said.size)
        assertEquals("09:05", t.said[0].time); assertEquals("おはよう😀", t.said[0].body)
        assertEquals("一行目\n\n三行目 10:00 に集合", t.said[3].body); assertEquals("2026-12-28", t.said[3].day)
        assertEquals(Kind.STICKER, t.said[4].kind); assertEquals("2026-12-29", t.said[4].day)
        assertEquals(Kind.UNSENT, t.said[5].kind); assertNull(t.said[5].name)
        assertEquals("13:02", t.said[6].time); assertEquals(Kind.CALL, t.said[6].kind)
        assertEquals("\"引用だけ\"", t.said[7].body); assertEquals("囲みのない\n続き", t.said[8].body)
    }
    @Test fun `複数行の発言が続く場合`() {
        val t = LineText.parse("2026/12/28(月)\n10:00\ta\t\"x\ny\"\n10:01\tb\t\"p\nq\"\n10:02\ta\t\"閉じない\n次の行\n10:03\tb\tz")
        assertEquals(listOf("x\ny", "p\nq", "\"閉じない\n次の行", "z"), t.said.map { it.body })
    }
    @Test fun `文字コードと改行`() {
        val crlf = text.replace("\n", "\r\n")
        assertEquals(LineText.parse(text), LineText.parse(LineText.decode(byteArrayOf(0xEF.toByte(), 0xBB.toByte(), 0xBF.toByte()) + crlf.toByteArray())))
        assertEquals("日本語", LineText.decode("日本語".toByteArray(charset("windows-31j"))))
        for (bad in listOf("", "ただの文章", "2026.12.28 月曜日\n10:00 a b")) assertThrows(LineFormatException::class.java) { LineText.parse(bad) }
        assertThrows(LineFormatException::class.java) { LineText.decode(byteArrayOf(1, 0, 2, 0)) }
    }

    private var n = 0
    private fun olds(vararg s: String) = s.map { x -> val (t, p, b) = x.split("|"); Old("m${n++}", "2026-12-28", t, p, Kind.TEXT, b) }
    private fun news(vararg s: String) = s.map { x -> val (t, p, b) = x.split("|"); New("2026-12-28", t, p, Kind.TEXT, b) }
    private fun check(m: Merged, added: Int, held: Int, same: Int, missing: Int) = assertEquals(listOf(added, held, same, missing), listOf(m.added, m.held, m.same, m.missing))
    @Test fun `同じ履歴なら追加はゼロ`() { val s = arrayOf("10:00|a|はい", "10:00|a|はい", "10:01|b|うん"); check(Merge.of(olds(*s), news(*s)), 0, 0, 3, 0) }
    @Test fun `同じ分の同じ文は回数どおりに残す`() = check(Merge.of(olds("10:00|a|はい"), news("10:00|a|はい", "10:00|a|はい", "10:00|a|はい")), 2, 0, 1, 0)
    @Test fun `間に入った発言の順番を守る`() {
        val o = olds("10:00|a|1", "10:00|a|3"); val m = Merge.of(o, news("10:00|a|1", "10:00|b|2", "10:00|a|3"))
        assertEquals(listOf(o[0].id, null, o[1].id), m.groups.values.single().map { it.old })
    }
    @Test fun `短くなった履歴で記録を消さない`() { check(Merge.of(olds("09:00|a|古い", "10:00|a|x", "10:05|a|消えた", "11:00|b|y"), news("10:00|a|x", "11:00|b|y", "12:00|a|z")), 1, 0, 2, 1) }
    @Test fun `取り消しや編集かもしれないものは保留する`() = check(Merge.of(olds("10:00|a|まちがい"), news("10:00|a|なおした")), 0, 1, 0, 1)
    @Test fun `話した人が違えば別の発言`() = check(Merge.of(olds("10:00|a|x"), news("10:00|a|x", "10:00|b|x")), 1, 0, 1, 0)
    @Test fun `改名を見つける`() {
        val o = olds("10:00|p1|こんにちは", "10:01|p2|やあ", "10:02|p1|元気？"); val s = listOf(Said("2026-12-28", "10:00", "新しい名前", Kind.TEXT, "こんにちは"), Said("2026-12-28", "10:02", "新しい名前", Kind.TEXT, "元気？"))
        assertEquals("p1", Merge.renamed(o, s, "新しい名前")); assertNull(Merge.renamed(o, s.take(1), "新しい名前"))
    }
    private fun talk(title: String?, vararg n: String) = Talk(title, n.map { Said("2026-12-28", "10:00", it, Kind.TEXT, "x") })
    @Test fun `自分を尋ねずに決める`() {
        assertEquals("栗山", Merge.myName(talk("花子", "花子", "栗山"), emptySet())) // 題が相手
        assertEquals("栗山", Merge.myName(talk("グループ", "a", "栗山", "b"), setOf("栗山"))) // 前の答え
        assertNull(Merge.myName(talk("グループ", "a", "b", "c"), emptySet())); assertNull(Merge.myName(talk("あだ名", "花子", "栗山"), emptySet())); assertNull(Merge.myName(talk(null, "花子", "栗山"), emptySet()))
        assertNull(Merge.myName(talk("花子", "花子", "新名"), setOf("栗山", "花子")).takeIf { it != "新名" }) // 相手を自分と取り違えない
        assertNull(Merge.myName(talk("グループ", "栗山", "旧名"), setOf("栗山", "旧名"))) // 手がかりが2つ
        assertNull(Merge.myName(talk("花子", "花子"), emptySet()))
    }
    @Test fun `別人と改名を見分ける`() {
        val o = olds("10:00|a|1", "10:01|b|2"); fun s(vararg b: String) = b.mapIndexed { i, x -> Said("2026-12-28", "10:0$i", "n", Kind.TEXT, x) }
        assertEquals(true, Merge.overlaps(o, s("1", "2"))); assertEquals(false, Merge.overlaps(o, s("x", "y"))); assertNull(Merge.overlaps(emptyList(), s("1")))
    }
    @Test fun `通話の記録と、通話の話を区別する`() {
        for (c in listOf("通話時間 0:07", "通話時間 1:02:03", "不在着信", "通話をキャンセルしました。", "通話に応答がありませんでした。", "☎ 通話時間 0:07")) assertEquals(c, Kind.CALL, Kind.of("a", c))
        for (t in listOf("通話しよう", "通話時間 長いね", "不在着信あったよ", "きのうの通話時間 0:07")) assertEquals(t, Kind.TEXT, Kind.of("a", t))
    }
    private val today = java.time.LocalDate.of(2026, 12, 31)
    private fun n(t: String, l: Int, y: Int, r: Int, b: Int, id: String = "", cls: String = "TextView", e: Boolean = false) = Node(t, id, cls, l, y, r, b, e)
    private val frame = listOf(n("架空 花子(3)", 200, 100, 600, 160, "header_title"), n("", 0, 2200, 900, 2300, "input", "EditText", true))
    @Test fun `画面から読み取る`() {
        val s = ScreenText.parse(frame + listOf(n("12月30日(水)", 400, 300, 700, 340), n("こんにちは", 120, 400, 500, 460), n("21:00", 510, 430, 600, 460),
            n("自分の話\n二行", 500, 500, 1000, 620), n("既読", 400, 560, 480, 590), n("午後9:01", 400, 590, 490, 620), n("今日", 400, 700, 700, 740), n("はい", 700, 800, 1000, 860), n("既読\n9:02", 600, 800, 690, 860),
            n("花", 120, 900, 200, 930, "row_sender"), n("時刻が見えない", 120, 2100, 500, 2160)), today, 2400)!!
        assertEquals("架空 花子", s.talk); assertEquals(1, s.unsure)
        assertEquals(listOf(Seen("2026-12-30", "21:00", false, null, "こんにちは"), Seen("2026-12-30", "21:01", true, null, "自分の話\n二行"), Seen("2026-12-31", "09:02", true, null, "はい")), s.seen)
    }
    /** 実機の「画面の作りの報告」（2027-01-01）と同じ並び。会話は架空 */
    @Test fun `本物の部品名があれば発言だけを読み、引用を発言にしない`() {
        fun x(t: String, l: Int, top: Int, r: Int, b: Int, id: String, c: String = "TextView") = Node(t, id, c, l, top, r, b, c == "EditText")
        val s = ScreenText.parse(listOf(x("戻る", 0, 100, 100, 200, "header_up_button_bg", "LinearLayout"), x("架空 花子", 110, 110, 500, 190, "header_title"),
            x("既読", 220, 1180, 300, 1210, "chat_ui_row_read_count"), x("10:00", 220, 1215, 310, 1250, "chat_ui_row_timestamp"),
            x("架空 花子のアイコン", 340, 980, 400, 1040, "chat_ui_sender_avatar", "ImageView"), x("架空 花子", 430, 980, 900, 1015, "chat_ui_sender_name"), x("引用された文", 430, 1020, 900, 1060, "chat_ui_content_text"), x("返信の本文です", 340, 1090, 1000, 1240, "chat_ui_message_text"),
            x("1月1日(金)", 440, 1680, 640, 1720, "chat_ui_date_indicator_text"),
            x("架空 花子", 110, 1740, 300, 1770, "chat_ui_sender_name"), x("引用", 110, 1772, 300, 1800, "chat_ui_content_text"), x("おめでとう", 110, 1810, 400, 1880, "chat_ui_message_text"), x("0:01", 410, 1850, 500, 1880, "chat_ui_row_timestamp"),
            x("", 330, 2000, 800, 2100, "chat_ui_message_edit", "EditText")), LocalDate.of(2027, 1, 1), 2400)!!
        assertEquals(0, s.unsure); assertEquals(listOf(Seen(null, "10:00", true, null, "返信の本文です"), Seen("2027-01-01", "00:01", false, null, "おめでとう")), s.seen); assertEquals(2, s.parts.size)
    }
    @Test fun `日付の区切りが見えない発言の日付を、つながりから決める`() {
        fun m(t: String, b: String, d: String? = null) = Seen(d, t, true, null, b)
        fun scr(vararg p: List<Seen>, talk: String = "花子") = Screen(talk, p.toList().flatten(), 0, p.toList())
        val c = DayChain(); val a = m("10:00", "ひとつめの話"); val b = m("10:05", "ふたつめの話"); val z = m("10:09", "みっつめの話"); val d = "2026-12-30"
        assertEquals(listOf(b, z), c.add(scr(listOf(b, z)))); assertEquals(listOf(a, b), c.add(scr(listOf(a, b))))
        assertEquals(setOf(a.copy(day = d), b.copy(day = d), z.copy(day = d)), c.add(scr(listOf(a.copy(day = d)))).toSet()) // 区切りが見えたら、通り過ぎた分にも付く
        assertEquals(listOf(z.copy(day = d)), c.add(scr(listOf(z))))
        assertEquals(listOf(a.copy(day = "2026-12-29")), c.add(scr(listOf(a.copy(day = "2026-12-29"))))) // 食い違えば、見えた日付だけを信じる
        val k = m("11:00", "はい"); c.add(scr(listOf(k.copy(day = d)))); assertEquals(listOf(k), c.add(scr(listOf(k)))) // 短い文ではつながない
        assertEquals(listOf(z), c.add(scr(listOf(z), talk = "太郎")))
    }
    @Test fun `書き換え途中の画面の、時刻の混ざりを記録しない`() {
        val now = "2027-01-01" to "13:46"; val old = Seen("2026-12-30", "16:58", false, null, "前の発言"); val bad = Seen("2027-01-01", "12:10", true, null, "新年のあいさつ"); val good = bad.copy(time = "13:46")
        fun scr(vararg x: Seen) = Screen("花子", x.toList(), 0, x.toList().groupBy { it.day }.values.toList())
        val s = Steady(); assertTrue(s.add(scr(old), 0, now).seen.isEmpty()); assertTrue(s.pending); assertEquals(listOf(old), s.add(scr(old, bad), 750, now).seen)
        assertEquals(listOf(old), s.add(scr(old, good), 1100, now).seen); assertTrue(s.pending); assertEquals(listOf(old, good), s.add(scr(old, good), 1850, now).seen); assertFalse(s.pending)
        val f = Steady(); val late = bad.copy(time = "16:58"); f.add(scr(late), 0, now); assertTrue(f.add(scr(late), 9000, now).seen.isEmpty()) // まだ来ていない時刻
    }
    @Test fun `前の版で混ざった写しを除き、本当の2回の発言は残す`() {
        val d = "2027-01-01"; val o = listOf(old("2026-12-30", "16:58", "you", "承知しました"))
        assertEquals(listOf("13:46"), Provisional.of(listOf(au(d, "13:46", true, "新年のあいさつ"), au(d, "16:58", true, "新年のあいさつ")), o, "me").items.map { it.time })
        assertEquals(listOf("13:46", "15:00"), Provisional.of(listOf(au(d, "13:46", true, "新年のあいさつ"), au(d, "15:00", true, "新年のあいさつ")), o, "me").items.map { it.time })
    }
    @Test fun `送る PDF の名前を安全にする`() {
        assertEquals("論文＃1.pdf", ShareOut.clean("論文＃1.pdf")); assertEquals("_.._x.pdf", ShareOut.clean("/../x")); assertEquals("KuriTexWork.pdf", ShareOut.clean(" .pdf")); ShareOut.clean("a".repeat(99)).let { assertEquals(it, ShareOut.clean(it)) }
    }
    @Test fun `トーク画面でなければ読まない`() {
        assertNull(ScreenText.parse(listOf(n("検索", 0, 100, 900, 160, "", "EditText", true), n("花子", 100, 300, 400, 340), n("21:00", 900, 300, 1000, 340)), today, 2400))
        assertNull(ScreenText.day("3.14", today)); assertNull(ScreenText.day("1/2", today)); assertEquals("2025-12-31", ScreenText.day("2025/12/31(水)", today).toString()); assertEquals("2026-01-05", ScreenText.day("1月5日(月)", today).toString())
    }
    @Test fun `報告に文字を入れない`() { val r = ScreenText.shape(frame + n("ひみつ", 100, 500, 300, 540, "msg"), today, 1080, 2400); assertFalse("ひみつ" in r || "花子" in r); assertTrue("msg" in r) }
    private fun au(day: String?, t: String, self: Boolean, b: String, src: String = "S", n: Int = 1, seen: String = "2026-12-31", who: String? = null) = Auto(0, src, "花子", day, t, who, self, b, n, seen)
    private fun old(day: String, t: String, p: String?, b: String) = Old("m", day, t, p, Kind.TEXT, b)
    @Test fun `原文のない発言だけを、仮の記録にする`() {
        val d = "2026-12-28"; val o = listOf(old(d, "10:00", "me", "はい"), old(d, "10:05", "you", "うん"))
        val p = Provisional.of(listOf(au(d, "10:00", true, "はい"), au(d, "10:03", false, "原文にない"), au(d, "10:05", false, "うん", n = 2), au(d, "10:05", true, "うん"), au(d, "11:00", true, "あと"), au(d, "11:00", true, "あと", seen = "2027-01-01"), au("2026-12-27", "09:00", false, "前の日")), o, "me")
        assertEquals(listOf(Prov("2026-12-27", "09:00", false, null, "前の日", 0), Prov(d, "10:05", false, null, "うん", 1), Prov(d, "10:05", true, null, "うん", 0), Prov(d, "11:00", true, null, "あと", 0)), p.items); assertEquals(0, p.undated)
        assertEquals(listOf(Prov(d, "11:00", true, null, "あと", 0)), Provisional.of(listOf(au(d, "11:00", true, "あと")), emptyList(), null).items)
    }
    @Test fun `通知と画面の同じ発言を、1件にする`() {
        val d = "2026-12-28"; val long = "これはとても長い文章なので途中で切れます"
        val p = Provisional.of(listOf(au(d, "10:00", false, long), au(d, "10:01", false, "これはとても長い文章なので…", "N", who = "花子"), au(null, "10:10", false, "日付なし"), au(d, "10:10", false, "日付なし", "N", who = "花子"), au(null, "10:20", true, "自分の日付なし"), au(d, "10:30", false, "花子がスタンプを送信しました", "N", who = "花子"), au(d, "10:40", false, "通知だけ", "N", who = "花子")), emptyList(), null)
        assertEquals(listOf(long, "日付なし", "通知だけ"), p.items.map { it.body }); assertEquals(1, p.undated)
        assertTrue(Provisional.of(listOf(au(d, "10:06", false, "うん", "N"), au(null, "10:05", false, "うん")), listOf(old(d, "10:05", "you", "うん")), "me").let { it.items.isEmpty() && it.undated == 0 })
    }
    @Test fun `読み落としを数える`() {
        val d = "2026-12-28"; val o = (0..5).map { old(d, "10:0$it", "me", "話$it") }
        assertEquals(4 to 3, AutoCheck.cover(listOf(au(d, "10:01", true, "話1"), au(d, "10:02", true, "話2"), au(d, "10:04", true, "話4"), au(d, "10:09", true, "ない")), o)); assertEquals(0 to 0, AutoCheck.cover(emptyList(), o))
    }
    @Test fun `自動記録を原文と比べる`() {
        fun a(day: String?, t: String, self: Boolean, b: String) = Auto(0, "S", "x", day, t, null, self, b, 1, "2026-12-31")
        val o = olds("10:00|me|はい", "10:01|you|これはとても長い文章なので途中で切れます", "10:02|you|うん")
        assertEquals(Score(6, 2, 1, 1, 1, 1), AutoCheck.of(listOf(a("2026-12-28", "10:00", true, "はい"), a(null, "10:02", false, "うん"), a(null, "10:00", false, "はい"), a("2026-12-01", "10:02", false, "うん"), a("2026-12-28", "10:01", false, "これはとても長い文章なので…"), a(null, "11:00", false, "ない")), o, "me"))
    }
}
