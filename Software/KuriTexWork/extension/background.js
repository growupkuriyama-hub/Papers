// ツールバーのアイコンから、前回の作品を新しいタブで開く
chrome.action.onClicked.addListener(() => chrome.tabs.create({ url: "editor.html" }));

// バージョン更新で読み直した後、開いていた作品を元の位置に開き直す
let done = false;
async function reopenTabs() {
  if (done) return;
  done = true;
  const { reopen } = await chrome.storage.local.get("reopen");
  if (!reopen) return;
  await chrome.storage.local.remove("reopen");
  if (Date.now() - reopen.at > 60000) return;
  for (const t of [...reopen.tabs].sort((a, b) => a.windowId - b.windowId || a.index - b.index)) {
    const { windowId, ...rest } = t;
    await chrome.tabs.create({ ...rest, windowId }).catch(() => chrome.tabs.create({ url: t.url, active: t.active }));
  }
}
chrome.runtime.onInstalled.addListener(reopenTabs);
reopenTabs();
