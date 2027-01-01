package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.app.AlertDialog
import android.app.DatePickerDialog
import android.graphics.Color
import android.graphics.drawable.GradientDrawable
import android.os.Bundle
import android.text.Editable
import android.text.TextWatcher
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.view.inputmethod.EditorInfo
import android.view.inputmethod.InputMethodManager
import android.widget.*
import io.github.growupkuriyama.kuriline.data.Filter
import io.github.growupkuriyama.kuriline.data.Msg
import io.github.growupkuriyama.kuriline.data.Person
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.data.Target
import io.github.growupkuriyama.kuriline.line.Kind
import java.time.LocalDate

/** 端末内の履歴を、人物、時期、言葉で探す。自分の発言は右側の緑、相手は左側の灰色 */
class HistoryActivity : Activity() {
    private lateinit var store: Store
    private var f = Filter(); private var rows = ArrayList<Msg>(); private var total = 0
    private var talks = listOf<Target>(); private var people = mapOf<String, Person>()
    private lateinit var list: ListView; private lateinit var talkButton: Button; private lateinit var whoButton: Button; private lateinit var whenButton: Button; private lateinit var orderButton: Button; private lateinit var count: TextView; private lateinit var held: Button; private lateinit var more: Button

    override fun onCreate(state: Bundle?) {
        super.onCreate(state); store = Store.of(this); f = Filter(target = intent.getStringExtra("target"))
        fun b(tap: () -> Unit) = Button(this).apply { isAllCaps = false; textSize = 14f; maxLines = 1; setOnClickListener { hideKeyboard(); tap() } }
        talkButton = b(::pickTalk); whoButton = b(::pickWho); whenButton = b(::pickWhen); orderButton = b { f = f.copy(newest = !f.newest); load() }
        held = b { f = f.copy(held = !f.held); load() }
        val word = EditText(this).apply { hint = "言葉で探す"; isSingleLine = true; imeOptions = EditorInfo.IME_ACTION_SEARCH
            setOnEditorActionListener { _, _, _ -> hideKeyboard(); true }
            addTextChangedListener(object : TextWatcher { // 打つたびに絞り込む。続けて打っている間は待つ
                private val go = Runnable { if (f.word != text.toString()) { f = f.copy(word = text.toString()); load() } }
                override fun beforeTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
                override fun onTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
                override fun afterTextChanged(s: Editable?) { removeCallbacks(go); postDelayed(go, 300) }
            }) }
        count = label("", 13f)
        list = ListView(this).apply { divider = null; adapter = Rows()
            setOnScrollListener(object : AbsListView.OnScrollListener { // 一覧を動かし始めたら、キーボードで隠さない
                override fun onScrollStateChanged(v: AbsListView, state: Int) { if (state == AbsListView.OnScrollListener.SCROLL_STATE_TOUCH_SCROLL) hideKeyboard() }
                override fun onScroll(v: AbsListView, first: Int, visible: Int, all: Int) {}
            }) }
        fun row(vararg v: View) = LinearLayout(this).apply { v.forEach { addView(it, LinearLayout.LayoutParams(0, dp(46), 1f)) } }
        setContentView(LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL; setBackgroundColor(Color.WHITE)
            addView(LinearLayout(context).apply { gravity = Gravity.CENTER_VERTICAL; setBackgroundColor(getColor(R.color.bar)); setPadding(dp(4), 0, dp(12), 0)
                addView(Button(context, null, android.R.attr.borderlessButtonStyle).apply { text = "‹"; textSize = 24f; contentDescription = "戻る"; setOnClickListener { finish() } }, LinearLayout.LayoutParams(dp(48), dp(48)))
                addView(label("トーク履歴", 17f), LinearLayout.LayoutParams(0, -2, 1f)); addView(count)
                more = Button(context, null, android.R.attr.borderlessButtonStyle).apply { text = "⋮"; textSize = 20f; setOnClickListener { hideKeyboard(); menu() } }; addView(more, LinearLayout.LayoutParams(dp(48), dp(48))) })
            addView(column(row(talkButton, whoButton), row(whenButton, orderButton), word, held).apply { setPadding(dp(8), dp(4), dp(8), 0) })
            addView(list, LinearLayout.LayoutParams(-1, 0, 1f))
        })
        load(); Thread { store.settle(); runOnUiThread { if (!isDestroyed) load() } }.start()
    }

    private fun hideKeyboard() { getSystemService(InputMethodManager::class.java).hideSoftInputFromWindow(list.windowToken, 0) }

    private fun load() {
        talks = store.targets(); people = store.people().associateBy { it.id }; rows = ArrayList(store.search(f, PAGE, 0)); total = store.count(f)
        val h = store.count(f.copy(held = true, word = "", person = null, self = null, from = null, to = null))
        talkButton.text = "相手: " + (talks.find { it.id == f.target }?.name ?: "すべて"); whoButton.text = "発言者: " + when { f.person != null -> name(people[f.person]); f.self == true -> "自分"; f.self == false -> "自分以外"; else -> "全員" }
        whenButton.text = if (f.from == null && f.to == null) "期間: すべて" else "${f.from ?: ""}〜${f.to ?: ""}"; orderButton.text = if (f.newest) "新しい順" else "古い順"
        more.visibility = if (f.target == null) View.GONE else View.VISIBLE
        held.visibility = if (h > 0 || f.held) View.VISIBLE else View.GONE; held.text = if (f.held) "確認待ちを閉じる" else "確認待ち $h 件"
        count.text = "$total 件"; (list.adapter as BaseAdapter).notifyDataSetChanged(); list.setSelection(0)
    }
    private fun name(p: Person?) = if (p == null) "" else if (p.self) "自分" else p.name

    private fun pickTalk() { AlertDialog.Builder(this).setTitle("相手").setItems((listOf("すべて") + talks.map { it.name }).toTypedArray()) { _, n -> f = f.copy(target = if (n == 0) null else talks[n - 1].id, person = null, self = null); load() }.show() }
    private fun pickWho() {
        val ps = people.values.filter { !it.self && (f.target == null || it.target == f.target) }
        AlertDialog.Builder(this).setTitle("発言者").setItems((listOf("全員", "自分", "自分以外") + ps.map { it.name }).toTypedArray()) { _, n -> f = f.copy(self = when (n) { 1 -> true; 2 -> false; else -> null }, person = if (n > 2) ps[n - 3].id else null); load() }.show()
    }
    private fun pickWhen() {
        AlertDialog.Builder(this).setTitle("期間").setItems(arrayOf("すべて", "この1か月", "この1年", "始まりの日を選ぶ", "終わりの日を選ぶ")) { _, n ->
            val now = LocalDate.now()
            when (n) { 0 -> { f = f.copy(from = null, to = null); load() }; 1 -> { f = f.copy(from = now.minusMonths(1).toString(), to = null); load() }; 2 -> { f = f.copy(from = now.minusYears(1).toString(), to = null); load() }
                else -> { val at = ((if (n == 3) f.from else f.to)?.let(LocalDate::parse)) ?: now; DatePickerDialog(this, { _, y, m, d -> val x = LocalDate.of(y, m + 1, d).toString(); f = if (n == 3) f.copy(from = x) else f.copy(to = x); load() }, at.year, at.monthValue - 1, at.dayOfMonth).show() } }
        }.show()
    }
    /** 選んでいる相手の、名前の変更と削除 */
    private fun menu() {
        val t = talks.find { it.id == f.target } ?: return
        AlertDialog.Builder(this).setTitle(t.name).setItems(arrayOf("名前を変える", "どれが自分かを選び直す", "この相手を消す")) { _, n -> when (n) { 0 -> rename(t); 1 -> self(t); else -> delete(t) } }.show()
    }
    private fun self(t: Target) {
        val ps = store.people(t.id)
        AlertDialog.Builder(this).setTitle("自分はどれですか？").setItems((ps.map { it.name + if (it.self) "（今の設定）" else "" } + "この中にいない").toTypedArray()) { _, n -> store.setSelf(t.id, ps.getOrNull(n)?.id); load() }.setNegativeButton("やめる", null).show()
    }
    private fun rename(t: Target) {
        val e = EditText(this).apply { setText(t.name); isSingleLine = true }
        AlertDialog.Builder(this).setTitle("名前を変える").setView(column(e)).setPositiveButton("決定") { _, _ -> e.text.toString().trim().let { if (it.isNotEmpty()) store.update(t.id, name = it) }; load() }.setNegativeButton("やめる", null).show()
    }
    private fun delete(t: Target) {
        val sent = store.wasSent(t.anon); fun gone() { store.remove(t); f = f.copy(target = null, person = null); load() }
        val b = AlertDialog.Builder(this).setTitle("「${t.name}」を消しますか？").setMessage("端末に取り込んだ会話を消します。元に戻せません。LINE のトークはそのままです。" + if (sent) "\n\nGitHub に送った分をどうするかも選んでください。消しても、過去のコミットには残ります。" else "").setNeutralButton("やめる", null)
        if (sent) b.setPositiveButton("端末だけ消す") { _, _ -> gone() }.setNegativeButton("GitHub からも消す") { _, _ -> store.forgetRemote(t); gone() } else b.setPositiveButton("消す") { _, _ -> gone() }
        b.show()
    }
    private fun act(m: Msg) {
        val b = AlertDialog.Builder(this).setTitle("${m.day} ${m.time}　${name(people[m.person])}").setMessage(m.body + if (m.prov) "\n\n（自動で読んだ、仮の記録です。原文を取り込むと置き換わります）" else "")
        if (m.state == Store.HOLD) b.setPositiveButton("別の発言として足す") { _, _ -> store.state(m.id, Store.OK); load() }.setNegativeButton("足さない") { _, _ -> store.state(m.id, Store.DROPPED); load() }.setNeutralButton("あとで", null)
        else b.setPositiveButton("閉じる", null).setNeutralButton(if (m.excluded) "同期に含める" else "この発言は同期しない") { _, _ -> store.exclude(m.id, !m.excluded); load() }
        b.show()
    }

    private inner class Rows : BaseAdapter() {
        override fun getCount() = rows.size
        override fun getItem(n: Int) = rows[n]
        override fun getItemId(n: Int) = n.toLong()
        override fun getView(n: Int, old: View?, parent: ViewGroup): View {
            if (n == rows.size - 1 && rows.size < total) list.post { if (rows.size < total) { rows.addAll(store.search(f, PAGE, rows.size)); notifyDataSetChanged() } }
            val m = rows[n]; val p = people[m.person]; val mine = p?.self == true
            return LinearLayout(this@HistoryActivity).apply {
                orientation = LinearLayout.VERTICAL; setPadding(dp(10), dp(3), dp(10), dp(3)); gravity = if (p == null) Gravity.CENTER_HORIZONTAL else if (mine) Gravity.END else Gravity.START
                if (n == 0 || rows[n - 1].day != m.day) addView(label(m.day, 13f).apply { gravity = Gravity.CENTER; setPadding(0, dp(10), 0, dp(6)) }, LinearLayout.LayoutParams(-1, -2))
                addView(label((if (p == null) "" else name(p) + "　") + m.time + (if (f.target == null) "　" + (talks.find { it.id == m.target }?.name ?: "") else "") + (if (m.prov) "　仮" else "") + (if (m.excluded) "　🔒同期しない" else ""), 12f), LinearLayout.LayoutParams(-2, -2))
                addView(label(m.body, 15f).apply { maxWidth = dp(290); setPadding(dp(10), dp(6), dp(10), dp(6)); background = GradientDrawable().apply { cornerRadius = dp(10).toFloat(); setColor(if (p == null) 0xFFFFFFFF.toInt() else if (mine) 0xFFD8F0C8.toInt() else 0xFFECECEC.toInt()) }; if (m.kind != Kind.TEXT) setTextColor(0xFF777777.toInt()) }, LinearLayout.LayoutParams(-2, -2))
                setOnClickListener { act(m) }
            }
        }
    }
    private companion object { const val PAGE = 200 }
}
