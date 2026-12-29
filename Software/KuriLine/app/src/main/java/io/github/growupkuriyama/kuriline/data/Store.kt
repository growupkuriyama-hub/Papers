package io.github.growupkuriyama.kuriline.data

import android.content.ContentValues
import android.content.Context
import android.database.sqlite.SQLiteDatabase
import android.database.sqlite.SQLiteOpenHelper
import java.security.MessageDigest
import java.util.UUID

/** 保存範囲。DB には name を書くので、名前を変えない */
enum class Scope(val label: String) { DEVICE("端末のみ"), SUMMARY("選択した要約を同期（v0.5 で対応予定）") }

/** 同期対象。[id] は表示名と無関係な、端末内だけの識別子 */
data class Target(val id: String, val name: String, val scope: Scope)

/** 端末内だけに置く登録内容と設定。版を上げても消さない。表を変えるときは onUpgrade と移行テストを必ず足す */
class Store(context: Context) : SQLiteOpenHelper(context, "kuriline.db", null, 1) {
    private val prefs = context.getSharedPreferences("settings", Context.MODE_PRIVATE)

    var skipUnread: Boolean
        get() = prefs.getBoolean("skip_unread", true) // 未読のトークを開くと既読になるため、既定では飛ばす
        set(v) = prefs.edit().putBoolean("skip_unread", v).apply()

    override fun onCreate(db: SQLiteDatabase) = db.execSQL("CREATE TABLE targets(id TEXT PRIMARY KEY, name TEXT NOT NULL, scope TEXT NOT NULL, created INTEGER NOT NULL)")
    override fun onUpgrade(db: SQLiteDatabase, old: Int, new: Int) { throw IllegalStateException("移行の処理がありません: $old → $new") }

    fun targets(): List<Target> = readableDatabase.query("targets", arrayOf("id", "name", "scope"), null, null, null, null, "created, id").use { c ->
        buildList { while (c.moveToNext()) add(Target(c.getString(0), c.getString(1), Scope.entries.find { it.name == c.getString(2) } ?: Scope.DEVICE)) }
    }
    fun add(name: String, scope: Scope) { writableDatabase.insertOrThrow("targets", null, ContentValues().apply { put("id", UUID.randomUUID().toString()); put("name", name); put("scope", scope.name); put("created", System.currentTimeMillis()) }) }
    fun setScope(id: String, scope: Scope) { writableDatabase.update("targets", ContentValues().apply { put("scope", scope.name) }, "id=?", arrayOf(id)) }
    fun remove(id: String) { writableDatabase.delete("targets", "id=?", arrayOf(id)) }

    /** 更新の前後で中身が変わっていないかを比べるための要約値。名前そのものは残さない */
    fun digest(): String = MessageDigest.getInstance("SHA-256").digest((targets().joinToString("\n") + "\n" + skipUnread).toByteArray()).joinToString("") { "%02x".format(it) }
}
