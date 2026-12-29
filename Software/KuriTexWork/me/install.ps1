$ErrorActionPreference = 'Stop'
$root = Join-Path $HOME KuriTexWork
$ext = Join-Path $root extension
if ((Get-Content "$ext\manifest.json" -Raw -Encoding UTF8 | ConvertFrom-Json).version -ne '1.8.2') { throw 'KuriTexWork 1.8.2 required' }
$git = (Get-Command git.exe -CommandType Application).Source
$bin = Join-Path $root 'manga-me'
New-Item -ItemType Directory -Force -Path $bin | Out-Null
$utf8 = New-Object System.Text.UTF8Encoding($false)
$backup = Join-Path $root ('backup-me-' + (Get-Date -Format yyyyMMddHHmmss))
New-Item -ItemType Directory -Path $backup | Out-Null
$origin = "https://raw.githubusercontent.com/growupkuriyama-hub/Papers/$revision/Software/KuriTexWork"
$hashes = @{
  'me/MangaMe.cs' = 'a36229add81a9bd00fe7188227b83f0689ae0faafc44811879776e335a5eda12'
  'extension/editor.html' = '11b058d0db814c29ee723fee7083a055ada94b40537f8931699d42d14ad00971'
  'extension/manga-me.js' = 'd57b5348ca3b6fc97b2fd9064e4abb1d7e2e1b02309878a9523eb1b93b986c27'
}
foreach ($rel in $hashes.Keys) {
  $file = Join-Path $bin (Split-Path $rel -Leaf)
  Invoke-WebRequest -UseBasicParsing "$origin/$rel" -OutFile $file
  if ((Get-FileHash $file).Hash -ne $hashes[$rel]) { throw "Hash mismatch $rel" }
}
$src = [IO.File]::ReadAllText("$bin\MangaMe.cs").Replace('"git.exe"', ('@"' + $git + '"'))
[IO.File]::WriteAllText("$bin\local.cs",$src,$utf8)
$compiler = "$env:WINDIR\Microsoft.NET\Framework64\v4.0.30319\csc.exe"
if (!(Test-Path $compiler)) { $compiler = "$env:WINDIR\Microsoft.NET\Framework\v4.0.30319\csc.exe" }
& $compiler /nologo /codepage:65001 /target:exe /reference:System.Windows.Forms.dll /reference:System.Web.Extensions.dll "/out:$bin\MangaMeProgress.exe" "$bin\local.cs"
if ($LASTEXITCODE -ne 0) { throw 'Build failed' }
$name = 'com.kuritexwork.manga_me'
$manifest = @{
  name=$name
  description='KuriTexManga Me file picker'
  path="$bin\MangaMeProgress.exe"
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
Write-Host 'KuriTexManga Me OK!  chrome://extensions' -ForegroundColor Green
