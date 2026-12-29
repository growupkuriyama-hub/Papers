@echo off
rem Rebuild the extension and the Windows helper from source (needs Node.js 22+ and Go 1.27+)
cd /d "%~dp0web" || exit /b 1
call npm ci || exit /b 1
node build.mjs ..\..\extension ..\..\LICENSES\npm || exit /b 1
cd /d "%~dp0host" || exit /b 1
set CGO_ENABLED=0
set GOOS=windows
set GOARCH=amd64
go build -trimpath -ldflags "-s -w" -o ..\..\native-host\bin\kuritexwork-host.exe . || exit /b 1
cd /d "%~dp0web" || exit /b 1
node release.mjs ..\.. || exit /b 1
echo Done. Run installer\install.bat next.
pause
