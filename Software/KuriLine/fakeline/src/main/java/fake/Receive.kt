package fake

import android.app.Activity
import android.content.Intent
import android.net.Uri
import android.os.Bundle
import android.util.Log
import android.widget.TextView
import java.security.MessageDigest

/** 試験用。共有された PDF を受け取り、名前、大きさ、SHA-256 を示す */
class Receive : Activity() {
    override fun onCreate(s: Bundle?) {
        super.onCreate(s); val u = intent.getParcelableExtra(Intent.EXTRA_STREAM, Uri::class.java)!!
        val name = contentResolver.query(u, null, null, null, null)!!.use { it.moveToFirst(); it.getString(0) + " " + it.getLong(1) }
        val b = contentResolver.openInputStream(u)!!.use { it.readBytes() }
        val t = "受け取り $name ${b.size} " + MessageDigest.getInstance("SHA-256").digest(b).joinToString("") { "%02x".format(it) }
        Log.i("FakeReceive", t); setContentView(TextView(this).apply { text = t })
    }
}
