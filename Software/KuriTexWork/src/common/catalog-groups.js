// 分類名・表示順は config/contents.json の groups が正本。旧版の一覧用に既定値を残す。
const DEFAULT_GROUPS = [["content","コンテンツ"],["juku","塾教材🐤"],["matheducation","数学教育👑"],["literature","文芸作品🌸"],["ehon","TexEhon💎"],["manga","TexManga✍"],["reading","論文精読📖"],["original","原典精読🌈"]];
export function groupsFromCatalog(catalog, includeJuku = true) {
  const groups = catalog?.groups === undefined ? DEFAULT_GROUPS : catalog.groups;
  const ids = new Set();
  if (!Array.isArray(groups) || !groups.every(g => {
    if (!Array.isArray(g) || g.length !== 2 || typeof g[0] !== "string" || !/^[a-z][a-z0-9_-]*$/.test(g[0]) || ids.has(g[0]) || typeof g[1] !== "string" || !g[1].trim()) return false;
    ids.add(g[0]); return true;
  }) || !ids.has("content")) throw new Error("作品分類の設定が正しくありません");
  return groups.filter(g => includeJuku || g[0] !== "juku").map(g => [...g]);
}
export function groupForWork(work, groups) {
  const tag = groups.some(g => g[0] === "juku") && work.id?.startsWith("juku-") ? "juku" : work.tag;
  return groups.some(g => g[0] === tag) ? tag : "content";
}
export function sameCatalog(a, b) {
  return JSON.stringify(a.works) === JSON.stringify(b.works) && JSON.stringify(a.groups) === JSON.stringify(b.groups);
}
