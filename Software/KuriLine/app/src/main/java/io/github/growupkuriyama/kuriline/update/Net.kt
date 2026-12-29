package io.github.growupkuriyama.kuriline.update

import io.github.growupkuriyama.kuriline.BuildConfig
import java.io.ByteArrayOutputStream
import java.io.File
import java.io.IOException
import java.net.HttpURLConnection
import java.net.URL
import java.security.MessageDigest

/** 更新の確認と取得だけに使う通信。認証情報は一切付けない */
class Net {
    @Volatile var cancelled = false

    private fun open(url: String): HttpURLConnection {
        var at = URL(url)
        repeat(6) {
            if (at.protocol != "https" && !BuildConfig.TRIAL) throw UpdateException("安全でない通信先でした。今の版のままにします。")
            val c = at.openConnection() as HttpURLConnection
            c.instanceFollowRedirects = false
            c.connectTimeout = 15000; c.readTimeout = 30000; c.useCaches = false
            c.setRequestProperty("User-Agent", "KuriLine/" + BuildConfig.VERSION_NAME)
            c.setRequestProperty("Accept-Encoding", "identity")
            if (url.startsWith(BuildConfig.API)) c.setRequestProperty("Accept", "application/vnd.github+json")
            when (val code = c.responseCode) {
                200 -> return c
                301, 302, 303, 307, 308 -> { val next = c.getHeaderField("Location"); c.disconnect(); at = URL(at, next ?: throw UpdateException("更新情報を取得できませんでした（$code）。")) }
                403, 429 -> { c.disconnect(); throw UpdateException("GitHub の利用回数の上限に達しています。1時間ほど待ってから、もう一度押してください。") }
                404 -> { c.disconnect(); throw UpdateException("配布場所が見つかりませんでした（404）。") }
                else -> { c.disconnect(); throw UpdateException("GitHub から取得できませんでした（$code）。") }
            }
        }
        throw UpdateException("更新情報を取得できませんでした（転送が多すぎます）。")
    }

    fun text(url: String): String {
        val c = open(url)
        try {
            val out = ByteArrayOutputStream(); val buf = ByteArray(16384)
            c.inputStream.use { s -> while (true) { val n = s.read(buf); if (n < 0) break; out.write(buf, 0, n); if (out.size() > 20_000_000) throw UpdateException("更新情報が大きすぎます。") } }
            return out.toString("UTF-8")
        } finally { c.disconnect() }
    }

    /** 大きさと SHA-256 が合ったときだけ [to] に残す。失敗や中止では何も残さない */
    fun download(info: ReleaseInfo, to: File, tick: (Long) -> Unit) {
        val part = File(to.path + ".part"); to.parentFile?.mkdirs(); part.delete(); to.delete()
        try {
            val c = open(info.apkUrl); val sha = MessageDigest.getInstance("SHA-256"); var got = 0L
            try {
                part.outputStream().use { out -> c.inputStream.use { s ->
                    val buf = ByteArray(65536)
                    while (true) {
                        if (cancelled) throw UpdateException(CANCELLED)
                        val n = s.read(buf); if (n < 0) break
                        got += n; if (got > info.size) throw UpdateException("ファイルの大きさが更新情報と一致しません。")
                        out.write(buf, 0, n); sha.update(buf, 0, n); tick(got)
                    }
                    out.fd.sync()
                } }
            } finally { c.disconnect() }
            if (got < info.size) throw IOException("short")
            if (sha.digest().hex() != info.sha256) throw UpdateException("ファイルの検証（SHA-256）に失敗しました。")
            if (!part.renameTo(to)) throw UpdateException("ファイルを保存できませんでした。")
        } finally { part.delete() }
    }

    companion object { const val CANCELLED = "ダウンロードをやめました。" }
}

fun ByteArray.hex() = joinToString("") { "%02x".format(it) }
