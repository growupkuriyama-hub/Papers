import groovy.json.JsonSlurper
import org.jetbrains.kotlin.gradle.dsl.JvmTarget

plugins {
    id("com.android.application")
    id("org.jetbrains.kotlin.android")
}

// 版の情報は releases/<版>.json だけに書く。指定がなければいちばん新しい版を作る
fun order(v: String) = v.split(".").fold(0) { a, x -> a * 1000 + x.toInt() }
val releases = rootDir.resolve("releases").listFiles()!!.map { it.name }.filter { Regex("""\d+\.\d+\.\d+\.json""").matches(it) }.map { it.removeSuffix(".json") }
val ver: String = (findProperty("kurilineVersion") as String?) ?: releases.maxByOrNull { order(it) }!!
val info = JsonSlurper().parse(rootDir.resolve("releases/$ver.json"), "UTF-8") as Map<*, *>
check(info["version"] == ver) { "releases/$ver.json の version が違います" }
val web = projectDir.resolve("webassets")
check(web.resolve("ktw/index.html").exists()) { "先に tools/build_web.sh を実行してください" }
// 両タブに出す「この版の変更点」。アプリ本体と同じビルドから入れる
val generated = layout.buildDirectory.dir("generated/kuriline").get().asFile
generated.resolve("ktw").mkdirs()
generated.resolve("ktw/kuriline.json").writeText(groovy.json.JsonOutput.toJson(mapOf("version" to ver, "notes" to info["notes"])))

android {
    namespace = "io.github.growupkuriyama.kuriline"
    compileSdk = 35
    defaultConfig {
        applicationId = "io.github.growupkuriyama.kuriline" // 変えると上書き更新できなくなる
        minSdk = 33
        targetSdk = 34
        versionCode = (info["versionCode"] as Number).toInt()
        versionName = ver
    }
    buildFeatures { buildConfig = true }
    flavorDimensions += "channel"
    productFlavors {
        create("prod") { // 本番。配布元は GitHub Releases に固定する
            dimension = "channel"
            buildConfigField("boolean", "TRIAL", "false")
            buildConfigField("String", "TAG_PREFIX", "\"kuriline-v\"")
            buildConfigField("String", "APK_PREFIX", "\"KuriLine-\"")
            buildConfigField("String", "API", "\"https://api.github.com/repos/growupkuriyama-hub/Papers/releases\"")
            buildConfigField("String", "DOWNLOAD", "\"https://github.com/growupkuriyama-hub/Papers/releases/download/\"")
            buildConfigField("String", "GITHUB", "\"https://api.github.com\"")
        }
        create("trial") { // 試験。別のアプリとして入り、模擬の配布元（エミュレータの親機）だけを見る
            dimension = "channel"
            applicationIdSuffix = ".trial"
            buildConfigField("boolean", "TRIAL", "true")
            buildConfigField("String", "TAG_PREFIX", "\"kuriline-v\"")
            buildConfigField("String", "APK_PREFIX", "\"KuriLine-\"")
            buildConfigField("String", "API", "\"http://10.0.2.2:8099/releases\"")
            buildConfigField("String", "DOWNLOAD", "\"http://10.0.2.2:8099/download/\"")
            buildConfigField("String", "GITHUB", "\"http://10.0.2.2:8099/api\"")
        }
    }
    buildTypes { release { isMinifyEnabled = false } } // 署名は tools/release_tool.py が apksigner で行う。Gradle には鍵を渡さない
    sourceSets["main"].assets.srcDirs(web, generated)
    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }
    lint { checkReleaseBuilds = false }
    dependenciesInfo { includeInApk = false }
}
kotlin { compilerOptions { jvmTarget.set(JvmTarget.JVM_17) } }

dependencies {
    testImplementation("junit:junit:4.13.2")
    testImplementation("org.json:json:20240303")
}

tasks.withType<Test>().configureEach { testLogging { events("failed"); exceptionFormat = org.gradle.api.tasks.testing.logging.TestExceptionFormat.FULL } }

tasks.withType<Test>().configureEach { testLogging { events("failed"); exceptionFormat = org.gradle.api.tasks.testing.logging.TestExceptionFormat.SHORT } }
