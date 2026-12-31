# KuriLine と Me同期をつなぐ手順

決まりの正本は、非公開の `Research-Library/Me/SYNC.md`「LINEの会話（KuriLine-Data）」（2026-12-31 本人の了承で追記）。ここには写しを置かない。

## データの形

`messages/<年-月>.jsonl` は、1行が1発言。

```json
{"id":"m-…","at":"2026-12-01T10:01:00+09:00","by":"self","is_self":true,"kind":"text","text":"…"}
```

`by` は `self`（本人）、`p1` `p2` …（相手）、`null`（通知）。`p1` が誰かは `conversation.json` の `speakers` に実名で書かれる。
