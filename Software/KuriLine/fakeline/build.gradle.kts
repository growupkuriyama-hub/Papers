plugins { id("com.android.application"); id("org.jetbrains.kotlin.android") }
android {
    namespace = "fake"
    compileSdk = 35
    defaultConfig { applicationId = "jp.naver.line.android"; minSdk = 33; targetSdk = 34; versionCode = 1; versionName = "fake" }
    compileOptions { sourceCompatibility = JavaVersion.VERSION_17; targetCompatibility = JavaVersion.VERSION_17 }
}
kotlin { compilerOptions { jvmTarget.set(org.jetbrains.kotlin.gradle.dsl.JvmTarget.JVM_17) } }
