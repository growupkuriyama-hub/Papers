package io.github.growupkuriyama.kuriline.sync

import android.content.Context
import android.security.keystore.KeyGenParameterSpec
import android.security.keystore.KeyProperties
import android.util.Base64
import io.github.growupkuriyama.kuriline.BuildConfig
import org.json.JSONException
import org.json.JSONObject
import java.net.HttpURLConnection
import java.net.URL
import java.security.KeyStore
import javax.crypto.Cipher
import javax.crypto.KeyGenerator
import javax.crypto.SecretKey
import javax.crypto.spec.GCMParameterSpec

/** 同期用の鍵を、Android Keystore の鍵で暗号化して置く。画面にもログにも出さない */
class Vault(context: Context) {
    private val prefs = context.getSharedPreferences("vault", Context.MODE_PRIVATE)
    private fun key(): SecretKey {
        val ks = KeyStore.getInstance("AndroidKeyStore").apply { load(null) }
        (ks.getKey(ALIAS, null) as? SecretKey)?.let { return it }
        return KeyGenerator.getInstance(KeyProperties.KEY_ALGORITHM_AES, "AndroidKeyStore").apply {
            init(KeyGenParameterSpec.Builder(ALIAS, KeyProperties.PURPOSE_ENCRYPT or KeyProperties.PURPOSE_DECRYPT).setBlockModes(KeyProperties.BLOCK_MODE_GCM).setEncryptionPaddings(KeyProperties.ENCRYPTION_PADDING_NONE).setKeySize(256).build())
        }.generateKey()
    }
    val has: Boolean get() = prefs.contains("token")
    fun save(token: String) {
        val c = Cipher.getInstance("AES/GCM/NoPadding").apply { init(Cipher.ENCRYPT_MODE, key()) }
        prefs.edit().putString("token", Base64.encodeToString(c.iv + c.doFinal(token.toByteArray()), Base64.NO_WRAP)).apply()
    }
    fun load(): String? = try {
        prefs.getString("token", null)?.let { val b = Base64.decode(it, Base64.NO_WRAP); String(Cipher.getInstance("AES/GCM/NoPadding").apply { init(Cipher.DECRYPT_MODE, key(), GCMParameterSpec(128, b, 0, 12)) }.doFinal(b, 12, b.size - 12)) }
    } catch (_: java.security.GeneralSecurityException) { null }
    fun clear() = prefs.edit().clear().apply()
    private companion object { const val ALIAS = "kuriline-sync" }
}

/** GitHub の API。送り先は BuildConfig で固定し、転送には従わない */
class GitHub(private val token: String) : Api {
    override fun call(method: String, path: String, body: JSONObject?): Reply {
        val c = URL(BuildConfig.GITHUB + path).openConnection() as HttpURLConnection
        try {
            c.instanceFollowRedirects = false; c.connectTimeout = 15000; c.readTimeout = 60000; c.useCaches = false
            if (method == "PATCH") { c.requestMethod = "PATCH" } else c.requestMethod = method
            c.setRequestProperty("Authorization", "Bearer $token"); c.setRequestProperty("Accept", "application/vnd.github+json"); c.setRequestProperty("X-GitHub-Api-Version", "2022-11-28"); c.setRequestProperty("User-Agent", "KuriLine/" + BuildConfig.VERSION_NAME)
            if (body != null) { c.doOutput = true; c.setRequestProperty("Content-Type", "application/json; charset=utf-8"); c.outputStream.use { it.write(body.toString().toByteArray()) } }
            val code = c.responseCode; val s = (if (code < 400) c.inputStream else c.errorStream)?.use { String(it.readBytes()) } ?: ""
            return Reply(code, try { JSONObject(s) } catch (_: JSONException) { JSONObject() })
        } finally { c.disconnect() }
    }

    companion object {
        const val REPO = "growupkuriyama-hub/Research-Library"
        const val ROOT = "KuriLine-Data" // Me/ には会話本文を置かない決まりなので、独立したフォルダーにする
        private val SHAPE = Regex("github_pat_[A-Za-z0-9_]{20,}")
        /** 登録の前の確認。強すぎる鍵、届かない鍵は受け付けない */
        fun examine(token: String) {
            if (!SHAPE.matches(token)) throw SyncException("「github_pat_」で始まる文字列を、そのまま全部貼ってください。権限の広い旧式の鍵（ghp_ など）は使えません。")
            val g = GitHub(token); PrivateSync(g, REPO, ROOT, NONE).check()
            if (g.call("GET", "/repos/growupkuriyama-hub/KuriTexWork-Comments", null).code == 200) throw SyncException("この鍵は、ほかの非公開リポジトリにも届きます。Research-Library だけを選んだ鍵を作ってください。")
        }
        private val NONE = object : Sent { override fun all() = emptyMap<String, String>(); override fun put(path: String, sha: String) {}; override fun remove(path: String) {} }
    }
}
