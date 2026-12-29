package io.github.growupkuriyama.kuriline

import io.github.growupkuriyama.kuriline.update.*
import org.json.JSONArray
import org.json.JSONObject
import org.junit.Assert.*
import org.junit.Test

class ReleaseTest {
    private val ch = Channel("app.x", "kuriline-v", "KuriLine-", "https://api/releases", "https://dl/")
    private fun rel(tag: String, draft: Boolean = false, pre: Boolean = false, vararg names: String = arrayOf("KuriLine-${tag.substringAfterLast('v')}.apk", "KuriLine-${tag.substringAfterLast('v')}.json")) =
        JSONObject().put("tag_name", tag).put("draft", draft).put("prerelease", pre).put("assets", JSONArray(names.map { JSONObject().put("name", it).put("state", "uploaded") }))
    private fun meta(v: String, code: Int, pkg: String = "app.x") = JSONObject().put("package", pkg).put("version", v).put("versionCode", code).put("apk", "KuriLine-$v.apk").put("size", 10).put("sha256", "a".repeat(64)).put("notes", JSONArray(listOf("変更"))).toString()
    private fun finder(pages: Map<Int, JSONArray>, json: String = meta("0.1.1", 101)) = ReleaseFinder(ch) { u -> if (u.endsWith(".json")) json else (pages[u.substringAfterLast("=").toInt()] ?: JSONArray()).toString() }
    private fun fails(f: () -> Unit) = assertThrows(UpdateException::class.java) { f() }

    @Test fun `他作品と下書きとプレリリースを除く`() {
        val list = JSONArray(listOf(rel("ktw-v9.9.9"), rel("kuriline-v0.3.0", draft = true), rel("kuriline-v0.2.0", pre = true), rel("kuriline-v0.1.1"), rel("kuriline-v0.1.0"), rel("kuriline-vX"), rel("kuriline-v0.9.0", names = arrayOf("KuriLine-0.9.0.apk"))))
        assertEquals(listOf("0.1.1", "0.1.0"), ReleaseFinder(ch) { "" }.pick(list).map { it.version.toString() })
        assertEquals("https://dl/kuriline-v0.1.1/KuriLine-0.1.1.apk", finder(mapOf(1 to list)).find()!!.apkUrl)
    }
    @Test fun `2ページ目にあっても見つける`() {
        val others = JSONArray((1..100).map { rel("ktw-v1.0.$it") })
        assertEquals(101L, finder(mapOf(1 to others, 2 to JSONArray(listOf(rel("kuriline-v0.1.1"))))).find()!!.versionCode)
    }
    @Test fun `対象がなければnull`() = assertNull(finder(mapOf(1 to JSONArray(listOf(rel("ktw-v1.0.0"))))).find())
    @Test fun `版は数として比べる`() = assertTrue(Version.parse("0.10.0")!! > Version.parse("0.9.9")!!)
    @Test fun `おかしな更新情報を拒む`() {
        val p = mapOf(1 to JSONArray(listOf(rel("kuriline-v0.1.1"))))
        fails { finder(p, meta("0.1.1", 101, "other")).find() }
        fails { finder(p, meta("0.1.2", 102)).find() }
        fails { finder(p, "{}").find() }
        fails { finder(p, "<html>").find() }
        fails { ReleaseFinder(ch) { "<html>" }.find() }
    }
    @Test fun `APK自身を確かめる`() {
        val now = ApkFacts("app.x", 100, "0.1.0", setOf("k")); val info = finder(mapOf(1 to JSONArray(listOf(rel("kuriline-v0.1.1"))))).find()!!
        val good = ApkFacts("app.x", 101, "0.1.1", setOf("k"))
        assertNull(ApkCheck.problem(good, now, info))
        for (bad in listOf(null, good.copy(packageName = "y"), good.copy(signers = setOf("z")), good.copy(signers = emptySet()), good.copy(versionCode = 100), good.copy(versionCode = 102), good.copy(versionName = "0.1.2"))) assertNotNull(ApkCheck.problem(bad, now, info))
    }
}
