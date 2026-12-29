@echo off
chcp 65001 >nul
title KuriTexWork
set "KTWEXE=%~dp0..\native-host\bin\kuritexwork-host.exe"
if not exist "%KTWEXE%" (
  echo kuritexwork-host.exe was not found.
  echo Please extract the whole ZIP file first, then run uninstall.bat again.
  pause
  exit /b 1
)
"%KTWEXE%" --uninstall
set "KTWERR=%errorlevel%"
echo.
pause
exit /b %KTWERR%
