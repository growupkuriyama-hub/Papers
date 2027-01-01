package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.content.Intent
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Typeface
import android.os.Bundle
import android.util.TypedValue
import android.view.Gravity
import android.view.View
import android.webkit.WebView
import android.widget.*
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.sync.Sender
import io.github.growupkuriyama.kuriline.sync.SyncJob
import io.github.growupkuriyama.kuriline.update.GrowUp

/** 上に三つのタブ、下に共通の GrowUp🌱。「KuriLine」は画面を持たず、押すとすぐ公式LINEを開く。タブを替えても両方の画面を生かしておき、読みかけの位置を保つ */
class MainActivity : Activity() {
    private lateinit var web: WebPane
    private lateinit var line: LinePane
    private lateinit var grow: GrowUp
    private lateinit var tabs: List<TextView>
    private lateinit var foot: LinearLayout
    private lateinit var key: Button
    private var right = false

    override fun onCreate(state: Bundle?) {
        super.onCreate(state)
        if (BuildConfig.TRIAL) WebView.setWebContentsDebuggingEnabled(true)
        val store = Store.of(this)
        val bar = getColor(R.color.bar)
        tabs = listOf("KuriTexWork", "KuriLine", "KuriLine設定").mapIndexed { n, t -> TextView(this).apply {
            text = t; setAutoSizeTextTypeUniformWithConfiguration(11, 17, 1, TypedValue.COMPLEX_UNIT_SP); gravity = Gravity.CENTER; setTextColor(Color.BLACK); isClickable = true; isFocusable = true; maxLines = 1
            setPadding(dp(4), 0, dp(4), 0); setOnClickListener { if (n == 1) line.openLine() else select(n == 2) }
        } }
        val head = LinearLayout(this).apply {
            gravity = Gravity.CENTER_VERTICAL; setBackgroundColor(bar); setPadding(dp(8), dp(2), dp(8), dp(2))
            addView(LinearLayout(context).apply { orientation = LinearLayout.VERTICAL; gravity = Gravity.CENTER
                addView(ImageView(context).apply { setImageResource(R.drawable.sticker); importantForAccessibility = View.IMPORTANT_FOR_ACCESSIBILITY_NO }, LinearLayout.LayoutParams(dp(30), dp(30)))
                addView(TextView(context).apply { text = (if (BuildConfig.TRIAL) "試験 " else "") + "v" + BuildConfig.VERSION_NAME; textSize = 10f; maxLines = 1; setTextColor(if (BuildConfig.TRIAL) 0xFFC00000.toInt() else 0xFF555555.toInt()) }, LinearLayout.LayoutParams(-2, -2)) })
            tabs.forEachIndexed { n, t -> addView(t, LinearLayout.LayoutParams(0, dp(52), if (n == 1) .8f else 1.1f)) }
        }
        val growButton = Button(this).apply { text = "GrowUp🌱 バージョン更新"; isAllCaps = false; textSize = 15f; setOnClickListener { grow.start() } }
        key = Button(this).apply { text = "鍵"; textSize = 15f; setOnClickListener { web.key() } }
        foot = LinearLayout(this).apply {
            setBackgroundColor(bar); setPadding(dp(8), dp(2), dp(8), dp(2))
            addView(growButton, LinearLayout.LayoutParams(0, dp(52), 1f)); addView(key, LinearLayout.LayoutParams(dp(72), dp(52)))
        }
        web = WebPane(this) { layout() }
        line = LinePane(this, store)
        grow = GrowUp(this, store) { growButton.isEnabled = !it }
        setContentView(LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            addView(head, LinearLayout.LayoutParams(-1, -2))
            addView(FrameLayout(context).apply { addView(web); addView(line) }, LinearLayout.LayoutParams(-1, 0, 1f))
            addView(foot, LinearLayout.LayoutParams(-1, -2))
        })
        select(state?.getBoolean("right") ?: false)
        state?.getString("work")?.let { if (it.isNotEmpty()) web.open(it) }
        grow.report()
    }

    private fun select(r: Boolean) {
        right = r
        // 大きさを変えずに隠す。GONE にすると、読んでいた位置と倍率が動く
        web.visibility = if (r) View.INVISIBLE else View.VISIBLE
        line.visibility = if (r) View.VISIBLE else View.GONE
        tabs.forEachIndexed { n, t ->
            val on = n == (if (r) 2 else 0)
            t.typeface = if (on) Typeface.DEFAULT_BOLD else Typeface.DEFAULT; t.isSelected = on
            t.paintFlags = if (on) t.paintFlags or Paint.UNDERLINE_TEXT_FLAG else t.paintFlags and Paint.UNDERLINE_TEXT_FLAG.inv()
        }
        layout()
    }
    /** 読んでいる間は下の帯を隠し、PDF を広く見せる */
    private fun layout() {
        key.visibility = if (right) View.GONE else View.VISIBLE
        foot.visibility = if (web.work.isEmpty() || right) View.VISIBLE else View.GONE
    }

    override fun onResume() { super.onResume(); line.refresh(); if (Sender.ready(this)) SyncJob.later(this, 5); grow.resume() }
    override fun onSaveInstanceState(out: Bundle) { super.onSaveInstanceState(out); out.putBoolean("right", right); out.putString("work", web.work) }
    override fun onDestroy() { grow.close(); web.destroy(); super.onDestroy() }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() { if (right) select(false) else if (!web.back()) moveTaskToBack(true) }

    @Deprecated("Deprecated in Java")
    override fun onActivityResult(q: Int, result: Int, data: Intent?) { if (q == PICK_FILE) web.picked(result, data) else super.onActivityResult(q, result, data) }

    companion object { const val PICK_FILE = 1 }
}
