import test from "node:test";
import assert from "node:assert/strict";
import {groupsFromCatalog, groupForWork, sameCatalog} from "./catalog-groups.js";
test("旧キャッシュと塾教材の分類", () => {
  const groups = groupsFromCatalog({});
  assert.equal(groups.find(g => g[0] === "juku")[1], "塾教材🐤");
  assert.equal(groupForWork({id:"juku-a",tag:"content"},groups), "juku");
  assert.equal(groupForWork({id:"juku-a",tag:"content"},groupsFromCatalog({},false)), "content");
});
test("名前だけの変更・並び替え・新分類も同期対象", () => {
  const works=[{id:"x",tag:"science"}];
  const a = {works,groups:groupsFromCatalog({groups:[["content","作品"],["science","理科"]]})};
  const b = {works,groups:groupsFromCatalog({groups:[["content","作品"],["science","理科教材"]]})};
  assert.equal(sameCatalog(a,b), false);
  assert.equal(sameCatalog(b,{works,groups:[...b.groups].reverse()}), false);
  assert.equal(sameCatalog(b,{works,groups:[...b.groups,["new","新規"]]}), false);
  assert.equal(sameCatalog(b,structuredClone(b)), true);
  assert.equal(groupForWork(works[0],b.groups), "science");
});
test("不正設定は取り込まない", () => {
  for (const groups of [null, [], [["content",""]], [["content","作品"],["content","重複"]], [["bad id","作品"]]]) assert.throws(()=>groupsFromCatalog({groups}));
});
