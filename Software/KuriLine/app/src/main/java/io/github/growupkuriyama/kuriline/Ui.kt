package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.app.AlertDialog
import android.content.Context
import android.view.View
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ProgressBar
import android.widget.TextView
import io.github.growupkuriyama.kuriline.line.LineFormatException
import io.github.growupkuriyama.kuriline.sync.SyncException
import java.io.IOException
import java.util.concurrent.Executors

fun Context.dp(n: Int) = (n * resources.displayMetrics.density + .5f).toInt()
fun Context.label(s: String, sp: Float = 15f) = TextView(this).apply { text = s; textSize = sp; setTextColor(0xFF333333.toInt()) }
fun Context.column(vararg v: View) = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL; setPadding(dp(20), dp(8), dp(20), dp(8)); v.forEach { addView(it, LinearLayout.LayoutParams(-1, -2)) } }
fun Activity.tell(title: String, text: String, then: () -> Unit = {}) { if (!isFinishing && !isDestroyed) AlertDialog.Builder(this).setTitle(title).setMessage(text).setPositiveButton("閉じる", null).setOnDismissListener { then() }.show() }

/** 時間のかかる作業を裏で行う。失敗は日本語で返し、本文や名前を含みうる例外の中身は出さない */
object Work {
    private val io = Executors.newSingleThreadExecutor()
    fun <T> run(a: Activity, title: String, work: () -> T, fail: (String) -> Unit, done: (T) -> Unit) {
        val d = AlertDialog.Builder(a).setTitle(title).setView(FrameLayout(a).apply { setPadding(a.dp(24), a.dp(16), a.dp(24), a.dp(16)); addView(ProgressBar(a, null, android.R.attr.progressBarStyleHorizontal).apply { isIndeterminate = true }) }).setCancelable(false).show()
        io.execute {
            val r = try { Result.success(work()) } catch (e: Exception) { Result.failure(e) }
            a.runOnUiThread {
                if (a.isDestroyed) return@runOnUiThread
                d.dismiss()
                r.onSuccess(done).onFailure { e -> fail(when (e) { is LineFormatException, is SyncException -> e.message!!; is IOException -> "通信か読み書きに失敗しました。電波の状態を確かめて、もう一度お試しください。"; is SecurityException -> "ファイルを読む許可がありませんでした。もう一度、LINE から送ってください。"; else -> "予期しない問題が起きました（${e.javaClass.simpleName}）。" }) }
            }
        }
    }
}
