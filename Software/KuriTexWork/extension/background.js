// ツールバーのアイコンから、前回の作品を新しいタブで開く
chrome.action.onClicked.addListener(() => chrome.tabs.create({ url: "editor.html" }));
