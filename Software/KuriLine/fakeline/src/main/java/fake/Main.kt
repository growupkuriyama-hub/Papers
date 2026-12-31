package fake

import android.app.*
import android.content.Intent
import android.os.Bundle
import android.view.Gravity
import android.widget.*

/** 試験用。トーク画面に似た並びを出し、頼まれたら通知を出す。会話は架空 */
class Main : Activity() {
    override fun onCreate(s: Bundle?) {
        super.onCreate(s)
        val list = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL }
        fun t(x: String, sp: Float = 16f) = TextView(this).apply { text = x; textSize = sp; maxWidth = 600 }
        fun row(self: Boolean, body: String, time: String) = list.addView(LinearLayout(this).apply { gravity = Gravity.BOTTOM or if (self) Gravity.END else Gravity.START; setPadding(20, 16, 20, 16); if (self) { addView(t("既読\n$time", 11f)); addView(t(body)) } else { addView(t(body)); addView(t(time, 11f)) } })
        list.addView(t("12月1日(火)", 12f).apply { gravity = Gravity.CENTER; maxWidth = 5000 })
        row(true, "おはよう 三角鉛筆の話", "0:01"); row(false, "なおした", "10:00"); row(true, "50%引き_セール", "10:03"); row(false, "原文にない発言", "10:09")
        setContentView(LinearLayout(this).apply { orientation = LinearLayout.VERTICAL
            addView(t("架空 花子", 18f).apply { setPadding(150, 30, 0, 30) }); addView(ScrollView(context).apply { addView(list) }, LinearLayout.LayoutParams(-1, 0, 1f)); addView(EditText(context).apply { setText("打ちかけの秘密") }) })
        note(intent)
    }
    override fun onNewIntent(i: Intent) { super.onNewIntent(i); note(i) }
    private fun note(i: Intent) {
        val b = i.getStringExtra("note") ?: return; val m = getSystemService(NotificationManager::class.java); m.createNotificationChannel(NotificationChannel("c", "c", NotificationManager.IMPORTANCE_DEFAULT))
        m.notify(1, Notification.Builder(this, "c").setSmallIcon(android.R.drawable.ic_dialog_email).setContentTitle("架空 花子").setContentText(b).setWhen(1000L * 60 * 60 * 24 * 20000).setShowWhen(true).build())
    }
}
