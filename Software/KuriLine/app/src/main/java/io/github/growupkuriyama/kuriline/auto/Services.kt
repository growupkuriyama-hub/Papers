package io.github.growupkuriyama.kuriline.auto

import android.accessibilityservice.AccessibilityService
import android.app.Notification
import android.content.ComponentName
import android.content.Context
import android.content.pm.PackageManager
import android.graphics.Rect
import android.os.Handler
import android.os.Looper
import android.os.SystemClock
import android.provider.Settings
import android.service.notification.NotificationListenerService
import android.service.notification.StatusBarNotification
import android.view.accessibility.AccessibilityEvent
import android.view.accessibility.AccessibilityNodeInfo
import android.widget.Toast
import io.github.growupkuriyama.kuriline.data.Store
import io.github.growupkuriyama.kuriline.line.DayChain
import io.github.growupkuriyama.kuriline.line.Node
import io.github.growupkuriyama.kuriline.line.ScreenText
import io.github.growupkuriyama.kuriline.line.Steady
import io.github.growupkuriyama.kuriline.sync.SyncJob
import java.time.Instant
import java.time.LocalDate
import java.time.LocalDateTime
import java.time.ZoneId
import java.util.concurrent.Executors

const val LINE = "jp.naver.line.android"

/**
 * 自動記録の設定。どちらも最初はオフ。
 * B の部品は最初から有効にしておく。あとから有効にしても、Android はユーザー補助の一覧を読み直さず、許可の画面に出てこないため。
 */
class AutoPrefs(private val c: Context) {
    private val p = c.getSharedPreferences("auto", Context.MODE_PRIVATE)
    val note = ComponentName(c, LineNotes::class.java); val screen = ComponentName(c, LineScreen::class.java)
    fun on(x: ComponentName) = if (x == screen) p.getBoolean("screen_on", false) else c.packageManager.getComponentEnabledSetting(x) == PackageManager.COMPONENT_ENABLED_STATE_ENABLED
    fun set(x: ComponentName, v: Boolean) {
        if (x == screen) { p.edit().putBoolean("screen_on", v).commit(); if (!v) { session = false; LineScreen.live?.disableSelf() }; return } // オフにしたら Android の許可も返す
        c.packageManager.setComponentEnabledSetting(x, if (v) PackageManager.COMPONENT_ENABLED_STATE_ENABLED else PackageManager.COMPONENT_ENABLED_STATE_DISABLED, PackageManager.DONT_KILL_APP)
    }
    private fun listed(key: String, x: ComponentName) = (Settings.Secure.getString(c.contentResolver, key) ?: "").split(':').any { ComponentName.unflattenFromString(it) == x }
    fun allowed(x: ComponentName) = listed(if (x == note) "enabled_notification_listeners" else Settings.Secure.ENABLED_ACCESSIBILITY_SERVICES, x)
    /** KuriLine の「LINEを開く」から入って、LINE を閉じるまでの間だけ true */
    var session: Boolean
        get() = p.getBoolean("session", false) && p.getBoolean("screen_on", false)
        set(v) = p.edit().putBoolean("session", v).commit().let { }
    var report: String
        get() = p.getString("report", "")!!
        set(v) = p.edit().putString("report", v).apply()
    var noteReport: String
        get() = p.getString("note_report", "")!!
        set(v) = p.edit().putString("note_report", v).apply()
}

private val io = Executors.newSingleThreadExecutor()

/** A. 届いた通知を読む。LINE 以外の通知は、中身を見ずに捨てる */
class LineNotes : NotificationListenerService() {
    override fun onNotificationPosted(s: StatusBarNotification) {
        if (s.packageName != LINE) return
        val n = s.notification; val x = n.extras
        if (n.flags and (Notification.FLAG_GROUP_SUMMARY or Notification.FLAG_ONGOING_EVENT) != 0) return
        val title = x.getCharSequence(Notification.EXTRA_TITLE)?.toString()?.trim().orEmpty()
        val group = x.getCharSequence(Notification.EXTRA_CONVERSATION_TITLE)?.toString()?.trim()
        @Suppress("DEPRECATION") val ms = x.getParcelableArray(Notification.EXTRA_MESSAGES)?.let { Notification.MessagingStyle.Message.getMessagesFromBundleArray(it) }.orEmpty()
        AutoPrefs(this).noteReport = "項目: " + x.keySet().filter { x.get(it) != null }.map { it.removePrefix("android.") }.sorted().joinToString(" ") + "\n会話形式: ${ms.size} 件、グループ名: ${if (group != null) "あり" else "なし"}、種類: ${n.category ?: "-"}"
        val got = if (ms.isNotEmpty()) ms.filter { it.senderPerson != null }.map { Triple(it.senderPerson?.name?.toString() ?: title, it.text?.toString().orEmpty(), it.timestamp) }
            else listOf(Triple(title, (x.getCharSequence(Notification.EXTRA_BIG_TEXT) ?: x.getCharSequence(Notification.EXTRA_TEXT))?.toString().orEmpty(), if (n.`when` > 0) n.`when` else s.postTime))
        val c = applicationContext
        io.execute { for ((who, body, at) in got) if (who.isNotEmpty() && body.isNotBlank()) { val t = LocalDateTime.ofInstant(Instant.ofEpochMilli(at), ZoneId.systemDefault()); Store.of(c).autoNote(group ?: who, who, body, t.toLocalDate().toString(), "%02d:%02d".format(t.hour, t.minute), at).let { if (it) SyncJob.later(c) } } }
    }
}

/** B. LINE の画面に見えている文字を読む。読むだけで、押す・入力するなどの操作は一切しない */
class LineScreen : AccessibilityService() {
    companion object { var live: LineScreen? = null; private set }
    private val h = Handler(Looper.getMainLooper()); private var away = 0; private var last = 0; private var told = false; private val chain = DayChain(); private val steady = Steady()
    private val look = Runnable { read() }
    /** LINE が前にいなくなったら、記録を終える */
    private val watch = object : Runnable {
        override fun run() {
            val p = AutoPrefs(this@LineScreen); if (!p.session) { told = false; h.postDelayed(this, 3000); return }
            val front = rootInActiveWindow?.packageName?.toString()
            away = if (front == LINE || front == null) 0 else away + 1
            if (front == LINE) read() // 中身がそろう前の知らせしか来ないことがあるので、見に行く
            if (away >= 4) { p.session = false; away = 0; told = false; last = 0; SyncJob.later(applicationContext, 20) }
            h.postDelayed(this, 3000)
        }
    }
    override fun onServiceConnected() { live = this; h.removeCallbacksAndMessages(null); h.post(watch) }
    override fun onAccessibilityEvent(e: AccessibilityEvent) { if (e.packageName == LINE && AutoPrefs(this).session && !h.hasCallbacks(look)) h.postDelayed(look, 400) }
    override fun onInterrupt() {}
    override fun onDestroy() { if (live === this) live = null; h.removeCallbacksAndMessages(null); super.onDestroy() }

    private fun read() {
        val p = AutoPrefs(this); val root = rootInActiveWindow ?: return
        if (!p.session || root.packageName != LINE) return
        val ns = ArrayList<Node>(); val box = Rect(); val end = SystemClock.uptimeMillis() + 1500
        fun walk(n: AccessibilityNodeInfo, depth: Int) {
            if (depth > 60 || ns.size > 2000 || SystemClock.uptimeMillis() > end || !n.isVisibleToUser) return
            n.getBoundsInScreen(box)
            val t = if (n.isEditable || n.isPassword) "" else (n.text ?: if (n.childCount == 0) n.contentDescription else null)?.toString().orEmpty()
            if (t.isNotEmpty() || n.isEditable) ns += Node(t, n.viewIdResourceName?.substringAfterLast('/').orEmpty(), n.className?.toString().orEmpty(), box.left, box.top, box.right, box.bottom, n.isEditable)
            for (i in 0 until n.childCount) n.getChild(i)?.let { walk(it, depth + 1) }
        }
        walk(root, 0)
        val m = resources.displayMetrics; root.getBoundsInScreen(box); val height = maxOf(box.bottom, m.heightPixels); val today = LocalDate.now()
        val raw = ScreenText.parse(ns, today, height)
        if (raw == null) { if (p.report.isEmpty() || p.report.startsWith("トーク画面と判断できず")) p.report = "トーク画面と判断できず（部品 ${ns.size}）\n" + ScreenText.shape(ns, today, m.widthPixels, height); return }
        val now = LocalDateTime.now(); val s = steady.add(raw, SystemClock.uptimeMillis(), now.toLocalDate().toString() to "%02d:%02d".format(now.hour, now.minute))
        if (steady.pending && !h.hasCallbacks(look)) h.postDelayed(look, 750) // もう一度見て、同じなら記録する
        val key = s.seen.hashCode(); if (key == last || s.seen.isEmpty()) return; last = key
        val got = chain.add(s)
        p.report = "発言と判断: ${s.seen.size}（自分 ${s.seen.count { it.self }}、日付不明 ${got.count { it.day == null }}）、判断できず: ${s.unsure}\n" + ScreenText.shape(ns, today, m.widthPixels, height)
        if (!told) { told = true; Toast.makeText(this, "KuriLine: このトークを記録しています", Toast.LENGTH_SHORT).show() }
        val c = applicationContext; io.execute { if (Store.of(c).autoSeen(s.talk, got, today.toString())) SyncJob.later(c) }
    }
}
