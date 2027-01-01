package io.github.growupkuriyama.kuriline

import android.app.Activity
import android.content.ClipData
import android.content.ContentProvider
import android.content.ContentValues
import android.content.Intent
import android.database.Cursor
import android.database.MatrixCursor
import android.net.Uri
import android.os.ParcelFileDescriptor
import android.provider.OpenableColumns
import android.util.Base64
import android.webkit.WebMessage
import android.webkit.WebMessagePort
import android.webkit.WebView
import java.io.File
import java.io.FileNotFoundException
import java.io.FileOutputStream
import java.io.IOException
import java.util.UUID

/**
 * 左タブで開いている PDF を、Android の共有画面へ渡す。
 * 同梱したページとだけつながる専用の口で、受け取れるのは PDF 1件だけ。送り先は本人が共有画面で選ぶ。
 */
class ShareOut(private val act: Activity) {
    private var port: WebMessagePort? = null
    private var file: File? = null; private var out: FileOutputStream? = null; private var size = 0L

    /** ページを開くたびに、新しい口を渡す */
    fun attach(web: WebView) {
        close(); val (mine, page) = web.createWebMessageChannel().let { it[0] to it[1] }; port = mine
        mine.setWebMessageCallback(object : WebMessagePort.WebMessageCallback() { override fun onMessage(p: WebMessagePort, m: WebMessage) { got(p, m.data ?: "") } })
        web.postWebMessage(WebMessage("share-port", arrayOf(page)), Uri.parse("https://" + WebPane.HOST))
    }
    fun close() { port?.close(); port = null; drop() }
    private fun drop() { try { out?.close() } catch (_: IOException) { }; out = null; file?.delete(); file = null }

    private fun got(p: WebMessagePort, s: String) {
        try {
            when {
                s.startsWith("b:") -> {
                    drop(); val (n, name) = s.substring(2).split(':', limit = 2); size = n.toLong(); if (size !in 5..MAX) throw IOException()
                    val root = File(act.cacheDir, DIR); root.listFiles()?.filter { System.currentTimeMillis() - it.lastModified() > DAY }?.forEach { it.deleteRecursively() }
                    file = File(File(root, UUID.randomUUID().toString()).apply { if (!mkdirs()) throw IOException() }, clean(name)).also { out = FileOutputStream(it) }
                }
                s.startsWith("d:") -> { val o = out ?: throw IOException(); o.write(Base64.decode(s.substring(2), Base64.NO_WRAP)); if (o.channel.position() > size) throw IOException() }
                s == "e:" -> {
                    val f = file ?: throw IOException(); out?.close(); out = null
                    if (f.length() != size || f.inputStream().use { i -> ByteArray(5).also { i.read(it) } }.decodeToString() != "%PDF-") throw IOException()
                    val u = Uri.Builder().scheme("content").authority(act.packageName + ".share").appendPath(f.parentFile!!.name).appendPath(f.name).build(); file = null // 送り先が読み終わるまで残す
                    act.startActivity(Intent.createChooser(Intent(Intent.ACTION_SEND).setType("application/pdf").putExtra(Intent.EXTRA_STREAM, u).apply { clipData = ClipData.newRawUri(null, u) }.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION), null))
                    p.postMessage(WebMessage("ok"))
                }
            }
        } catch (_: Exception) { drop(); if (s == "e:") p.postMessage(WebMessage("ng")) }
    }

    companion object {
        const val DIR = "share"; private const val MAX = 200L * 1024 * 1024; private const val DAY = 24 * 3600_000L
        fun clean(name: String): String = name.replace(Regex("""[\\/:*?"<>|\p{Cntrl}]"""), "_").trimStart('.', ' ').removeSuffix(".pdf").take(60).trim().ifEmpty { "KuriTexWork" } + ".pdf"
    }
}

/** 共有する PDF だけを、本人が選んだ送り先に、読み取り専用で渡す */
class ShareProvider : ContentProvider() {
    private fun file(u: Uri): File {
        val s = u.pathSegments; if (s.size != 2 || !Regex("[0-9a-f-]{36}").matches(s[0]) || s[1] != ShareOut.clean(s[1])) throw FileNotFoundException()
        return File(File(File(context!!.cacheDir, ShareOut.DIR), s[0]), s[1]).also { if (!it.isFile) throw FileNotFoundException() }
    }
    override fun onCreate() = true
    override fun getType(uri: Uri) = "application/pdf"
    override fun openFile(uri: Uri, mode: String): ParcelFileDescriptor { if (mode != "r") throw FileNotFoundException(); return ParcelFileDescriptor.open(file(uri), ParcelFileDescriptor.MODE_READ_ONLY) }
    override fun query(uri: Uri, projection: Array<String>?, selection: String?, args: Array<String>?, order: String?): Cursor {
        val f = file(uri); val cols = (projection ?: arrayOf(OpenableColumns.DISPLAY_NAME, OpenableColumns.SIZE)).filter { it == OpenableColumns.DISPLAY_NAME || it == OpenableColumns.SIZE }
        return MatrixCursor(cols.toTypedArray()).apply { addRow(cols.map { if (it == OpenableColumns.SIZE) f.length() else f.name }) }
    }
    override fun insert(uri: Uri, values: ContentValues?): Uri? = throw UnsupportedOperationException()
    override fun update(uri: Uri, values: ContentValues?, selection: String?, args: Array<String>?): Int = throw UnsupportedOperationException()
    override fun delete(uri: Uri, selection: String?, args: Array<String>?): Int = throw UnsupportedOperationException()
}
