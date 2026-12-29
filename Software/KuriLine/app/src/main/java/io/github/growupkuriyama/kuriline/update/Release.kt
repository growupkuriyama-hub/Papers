package io.github.growupkuriyama.kuriline.update

import org.json.JSONArray
import org.json.JSONException
import org.json.JSONObject

/** 利用者にそのまま見せてよい日本語の説明を持つ失敗 */
class UpdateException(message: String) : Exception(message)

data class Version(val major: Int, val minor: Int, val patch: Int) : Comparable<Version> {
    override fun compareTo(other: Version) = compareValuesBy(this, other, { it.major }, { it.minor }, { it.patch })
    override fun toString() = "$major.$minor.$patch"
    companion object {
        private val form = Regex("""(0|[1-9]\d{0,3})\.(0|[1-9]\d{0,3})\.(0|[1-9]\d{0,3})""")
        fun parse(s: String): Version? = form.matchEntire(s)?.destructured?.let { (a, b, c) -> Version(a.toInt(), b.toInt(), c.toInt()) }
    }
}

/** どの配布を自分の版とみなすか */
data class Channel(val packageName: String, val tagPrefix: String, val apkPrefix: String, val api: String, val download: String)

data class Candidate(val version: Version, val apkUrl: String, val jsonUrl: String)

data class ReleaseInfo(val version: Version, val versionCode: Long, val apkName: String, val size: Long, val sha256: String, val notes: List<String>, val apkUrl: String)

/** GitHub Releases から KuriLine の正式版だけを選ぶ。通信は [text] に任せる */
class ReleaseFinder(private val channel: Channel, private val text: (String) -> String) {
    /** 見つからなければ null */
    fun find(): ReleaseInfo? {
        val found = ArrayList<Candidate>()
        for (page in 1..MAX_PAGES) {
            val list = try { JSONArray(text("${channel.api}?per_page=$PER_PAGE&page=$page")) } catch (e: JSONException) { throw UpdateException("更新情報の形式が正しくありません。") }
            found += pick(list)
            if (list.length() < PER_PAGE) break
            if (page == MAX_PAGES) throw UpdateException("配布の一覧が多すぎて、最後まで確認できませんでした。")
        }
        val top = found.maxByOrNull { it.version } ?: return null
        return parse(text(top.jsonUrl), top)
    }

    /** 下書き、プレリリース、他作品、配布物が揃っていないものを除く */
    fun pick(list: JSONArray): List<Candidate> = (0 until list.length()).mapNotNull { i ->
        val r = list.optJSONObject(i) ?: return@mapNotNull null
        val tag = r.optString("tag_name")
        if (r.optBoolean("draft", true) || r.optBoolean("prerelease", true) || !tag.startsWith(channel.tagPrefix)) return@mapNotNull null
        val v = Version.parse(tag.removePrefix(channel.tagPrefix)) ?: return@mapNotNull null
        val assets = r.optJSONArray("assets") ?: return@mapNotNull null
        val names = (0 until assets.length()).mapNotNull { assets.optJSONObject(it) }.filter { it.optString("state", "uploaded") == "uploaded" }.map { it.optString("name") }
        val apk = "${channel.apkPrefix}$v.apk"; val json = "${channel.apkPrefix}$v.json"
        if (apk !in names || json !in names) return@mapNotNull null
        // 取得先は応答の URL を使わず、決まった場所から組み立てる
        Candidate(v, "${channel.download}$tag/$apk", "${channel.download}$tag/$json")
    }

    fun parse(body: String, c: Candidate): ReleaseInfo = try {
        val j = JSONObject(body)
        val notes = j.getJSONArray("notes").let { a -> (0 until a.length()).map { a.getString(it) } }
        val r = ReleaseInfo(c.version, j.getLong("versionCode"), j.getString("apk"), j.getLong("size"), j.getString("sha256").lowercase(), notes, c.apkUrl)
        if (j.getString("package") != channel.packageName) throw UpdateException("別のアプリの更新情報でした。今の版のままにします。")
        if (j.getString("version") != c.version.toString() || r.apkName != "${channel.apkPrefix}${c.version}.apk" || r.versionCode <= 0 || r.size !in 1..MAX_APK || !Regex("[0-9a-f]{64}").matches(r.sha256))
            throw UpdateException("更新情報の内容が一致しません。今の版のままにします。")
        r
    } catch (e: JSONException) { throw UpdateException("更新情報の形式が正しくありません。") }

    companion object { const val PER_PAGE = 100; const val MAX_PAGES = 20; const val MAX_APK = 300L * 1024 * 1024 }
}

/** APK の中身から読み取ったもの */
data class ApkFacts(val packageName: String, val versionCode: Long, val versionName: String?, val signers: Set<String>)

object ApkCheck {
    /** 問題があれば説明を返す。配布元のハッシュだけでは信用せず、APK 自身と今のアプリを比べる */
    fun problem(apk: ApkFacts?, now: ApkFacts, info: ReleaseInfo): String? = when {
        apk == null -> "ダウンロードしたファイルが壊れています。"
        apk.packageName != now.packageName -> "別のアプリのファイルでした。"
        apk.signers.isEmpty() || apk.signers != now.signers -> "署名が今のアプリと一致しません。正規の版ではない可能性があります。"
        apk.versionCode <= now.versionCode -> "今の版と同じか、古い版でした。"
        apk.versionCode != info.versionCode || apk.versionName != info.version.toString() -> "ファイルの版が更新情報と一致しません。"
        else -> null
    }
}
