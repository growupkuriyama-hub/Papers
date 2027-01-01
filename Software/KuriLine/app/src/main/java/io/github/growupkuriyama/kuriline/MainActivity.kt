package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.content.Intent
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Typeface
import android.os.Bundle
import android.view.Gravity
import android.view.View
import android.webkit.WebView
import android.widget.*
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.sync.Sender
import io.github.growupkuriyama.kuriline.sync.SyncJob
import io.github.growupkuriyama.kuriline.update.GrowUp

/** 上に二つのタブ、下に共通の GrowUp🌱。タブを替えても両方の画面を生かしておき、読みかけの位置を保つ */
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
        tabs = listOf("KuriTexWork", "KuriLine").mapIndexed { n, t -> TextView(this).apply {
            text = t; textSize = 17f; gravity = Gravity.CENTER; setTextColor(Color.BLACK); isClickable = true; isFocusable = true; maxLines = 1
            setPadding(dp(8), 0, dp(8), 0); setOnClickListener { select(n == 1) }
        } }
        val head = LinearLayout(this).apply {
            gravity = Gravity.CENTER_VERTICAL; setBackgroundColor(bar); setPadding(dp(8), dp(2), dp(8), dp(2))
            addView(ImageView(context).apply { setImageResource(R.drawable.sticker); importantForAccessibility = View.IMPORTANT_FOR_ACCESSIBILITY_NO }, LinearLayout.LayoutParams(dp(36), dp(36)))
            tabs.forEach { addView(it, LinearLayout.LayoutParams(0, dp(48), 1f)) }
            addView(TextView(context).apply { text = (if (BuildConfig.TRIAL) "試験 " else "") + "v" + BuildConfig.VERSION_NAME; textSize = 13f; setTextColor(if (BuildConfig.TRIAL) 0xFFC00000.toInt() else 0xFF555555.toInt()) })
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
            val on = (n == 1) == r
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

    override fun onResume() { super.onResume(); line.refresh(); if (Sender.ready(this) && Store.of(this).dirty) SyncJob.later(this, 5); grow.resume() }
    override fun onSaveInstanceState(out: Bundle) { super.onSaveInstanceState(out); out.putBoolean("right", right); out.putString("work", web.work) }
    override fun onDestroy() { grow.close(); web.destroy(); super.onDestroy() }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() { if (right) select(false) else if (!web.back()) moveTaskToBack(true) }

    @Deprecated("Deprecated in Java")
    override fun onActivityResult(q: Int, result: Int, data: Intent?) { if (q == PICK_FILE) web.picked(result, data) else super.onActivityResult(q, result, data) }

    companion object { const val PICK_FILE = 1 }
}
