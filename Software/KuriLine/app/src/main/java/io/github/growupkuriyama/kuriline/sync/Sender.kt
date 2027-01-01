package io.github.growupkuriyama.kuriline.sync

import android.app.job.JobInfo
import android.app.job.JobParameters
import android.app.job.JobScheduler
import android.app.job.JobService
import android.content.ComponentName
import android.content.Context
import android.os.SystemClock
import io.github.growupkuriyama.kuriline.BuildConfig
import io.github.growupkuriyama.kuriline.data.Store
import java.io.IOException
import java.time.LocalDateTime
import java.time.ZoneId
import java.time.format.DateTimeFormatter
import java.util.concurrent.Executors

/** 送る内容を作って送る。画面からの同期と、裏での自動の同期が、同時に走らないようにする */
object Sender {
    class Plan(val want: Map<String, String>, val gone: Set<String>)
    private fun now(p: String) = LocalDateTime.now().format(DateTimeFormatter.ofPattern(p))

    fun plan(store: Store): Plan {
        store.settle(); val active = store.conversations(); val zone = ZoneId.systemDefault(); val files = HashMap<String, String>()
        active.forEach { files += Export.files(it, zone) }
        // 「端末のみ」に戻しただけのトークは GitHub に残るが、一覧からは外れる
        if (files.isNotEmpty() || "index.json" in store.all()) files["index.json"] = Export.index(active)
        return Plan(files, store.gone(files.keys, active))
    }

    @Synchronized fun push(c: Context): Report {
        val store = Store.of(c); val vault = Vault(c)
        val token = vault.load() ?: run { vault.clear(); throw SyncException("保存した鍵を読めませんでした。もう一度登録してください。") }
        store.settle(); store.dirty = false // 送っている間に増えた分は、また dirty になる
        try {
            val p = plan(store); val r = PrivateSync(GitHub(token), GitHub.REPO, GitHub.ROOT, store).push(p.want, p.gone, mapOf("README.md" to Export.README))
            if (r.conflicts.isNotEmpty()) store.dirty = true
            store.lastSync = now("yyyy-MM-dd HH:mm") + if (r.conflicts.isEmpty()) "" else "（保留 ${r.conflicts.size}）"
            return r
        } catch (e: Exception) { store.dirty = true; throw e }
    }

    /** 本人が一度「送る」を押して、送り先と中身を見たあとだけ、自動で送る */
    fun ready(c: Context) = Store.of(c).let { it.autoSync && it.lastSync.isNotEmpty() } && Vault(c).has

    /** 裏での同期。電波のせいで送れず、あとでやり直すべきなら true */
    fun quiet(c: Context): Boolean {
        val s = Store.of(c)
        try { s.settle(); if (!ready(c) || !s.dirty) return false; val r = push(c); s.autoResult = now("M/d HH:mm ") + if (r.conflicts.isEmpty()) "送りました" else "一部を保留（GitHub 側で変更あり）" }
        catch (_: IOException) { s.autoResult = now("M/d HH:mm ") + "通信できず、やり直します"; return true }
        catch (e: SyncException) { s.autoResult = now("M/d HH:mm ") + "送れませんでした: " + e.message }
        catch (e: Exception) { s.autoResult = now("M/d HH:mm ") + "送れませんでした（${e.javaClass.simpleName}）" }
        return false
    }
}

/** 自動の同期を、電波のあるときに裏で行う */
class SyncJob : JobService() {
    override fun onStartJob(p: JobParameters): Boolean {
        synchronized(lock) { running = true; more = false; due = 0 }
        io.execute {
            val again = Sender.quiet(applicationContext)
            synchronized(lock) { running = false; jobFinished(p, again); if (!again && more) later(applicationContext) }
        }
        return true
    }
    override fun onStopJob(p: JobParameters) = true

    companion object {
        private const val ID = 7
        private val io = Executors.newSingleThreadExecutor(); private val lock = Any()
        private var running = false; private var more = false
        /** 予定した時刻。送り始めたら 0。終わりかけの送信を「まだ予定がある」と見誤ると、次の分が残るので、自分で覚える */
        private var due = 0L
        /** まとめて送るため、少し待つ。もう待っているものがあれば、早いほうに合わせる */
        fun later(c: Context, seconds: Long = 600) = synchronized(lock) {
            if (running) { more = true; return@synchronized } // 送っている最中に予定し直すと、その送信が止まる
            val js = c.getSystemService(JobScheduler::class.java); val ms = if (BuildConfig.TRIAL) 3000 else seconds * 1000; val at = SystemClock.elapsedRealtime() + ms
            if (due != 0L && due <= at && js.getPendingJob(ID) != null) return@synchronized
            js.schedule(JobInfo.Builder(ID, ComponentName(c, SyncJob::class.java)).setRequiredNetworkType(JobInfo.NETWORK_TYPE_ANY).setMinimumLatency(ms).build()); due = at
        }
    }
}
