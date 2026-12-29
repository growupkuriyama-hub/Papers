$ErrorActionPreference = 'Stop'
$root = Join-Path $HOME KuriTexWork
$ext = Join-Path $root extension
if ((Get-Content "$ext\manifest.json" -Raw -Encoding UTF8 | ConvertFrom-Json).version -notin @('1.8.2','1.8.3')) { throw 'KuriTexWork 1.8.2 or 1.8.3 required' }
$git = (Get-Command git.exe -CommandType Application).Source
$bin = Join-Path $root 'manga-me'
New-Item -ItemType Directory -Force -Path $bin | Out-Null
$utf8 = New-Object System.Text.UTF8Encoding($false)
$backup = Join-Path $root ('backup-me-' + (Get-Date -Format yyyyMMddHHmmss))
New-Item -ItemType Directory -Path $backup | Out-Null
$origin = "https://raw.githubusercontent.com/growupkuriyama-hub/Papers/$revision/Software/KuriTexWork"
$hashes = @{
  'me/MangaMe.cs' = 'addb12971ab5a323cf66e6e6dab87ba980adbb578c09c60569d750885af061e5'
  'extension/editor.html' = '11b058d0db814c29ee723fee7083a055ada94b40537f8931699d42d14ad00971'
  'extension/manga-me.js' = '8ed4cd9b57ca9a16acef07667dd90c373c1956ca5925509d95bb2b88afc29bd5'
}
foreach ($rel in $hashes.Keys) {
  $file = Join-Path $bin (Split-Path $rel -Leaf)
  Invoke-WebRequest -UseBasicParsing "$origin/$rel" -OutFile $file
  if ((Get-FileHash $file).Hash -ne $hashes[$rel]) { throw "Hash mismatch $rel" }
}
$gh = Get-Command gh.exe -CommandType Application -ErrorAction SilentlyContinue | Select-Object -First 1
$src = [IO.File]::ReadAllText("$bin\MangaMe.cs").Replace('"git.exe"', ('@"' + $git + '"'))
$ghPath = if ($gh) { $gh.Source } else { "$env:ProgramFiles\GitHub CLI\gh.exe" }
$src = $src.Replace('"gh.exe"', ('@"' + $ghPath + '"'))
[IO.File]::WriteAllText("$bin\local.cs",$src,$utf8)
$compiler = "$env:WINDIR\Microsoft.NET\Framework64\v4.0.30319\csc.exe"
if (!(Test-Path $compiler)) { $compiler = "$env:WINDIR\Microsoft.NET\Framework\v4.0.30319\csc.exe" }
& $compiler /nologo /codepage:65001 /target:exe /reference:System.Windows.Forms.dll /reference:System.Web.Extensions.dll "/out:$bin\MangaMeFast.exe" "$bin\local.cs"
if ($LASTEXITCODE -ne 0) { throw 'Build failed' }
$name = 'com.kuritexwork.manga_me'
$manifest = @{
  name=$name
  description='KuriTexManga Me file picker'
  path="$bin\MangaMeFast.exe"
  type='stdio'
  allowed_origins=@('chrome-extension://apififlnmpgilpopjoefpaagagbgbplb/')
}
[IO.File]::WriteAllText("$bin\host.json",($manifest | ConvertTo-Json),$utf8)
$key = "HKCU:\Software\Google\Chrome\NativeMessagingHosts\$name"
New-Item -Path $key -Force | Out-Null
Set-Item -Path $key -Value "$bin\host.json"
foreach ($file in @('manga-me.js','editor.html')) {
  if (Test-Path "$ext\$file") { Copy-Item "$ext\$file" $backup }
  Copy-Item "$bin\$file" "$ext\$file" -Force
}
if ($usageSeed) {
  [IO.File]::WriteAllText("$ext\usage-local.json",($usageSeed | ConvertTo-Json),$utf8)
}
Write-Host 'KuriTexManga Me OK!  chrome://extensions' -ForegroundColor Green
