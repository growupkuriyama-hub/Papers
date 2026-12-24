"""Run with Python 3 in this directory. Input files are read only."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
old = (root.parent / "period.tex").read_text().splitlines()
doc = (root / "section6-lightening-2026-12-25-astra.ja.md").read_text()
passage = doc.split("### 共通補題（英文比較用の全文）\n",1)[1].split("### 語数",1)[0]
parts = re.split(r"(?m)^#### .+\n",passage)[1:]
assert len(parts) == 4 and len(old) == 537
def counts(s):
    # Give both prose counts and prose plus one unit per mathematical span.
    s = s.replace("**Proof.**", "")
    s = re.sub(r"\\(?:cite|ref)\{[^}]*\}", "", s)
    s = re.sub(r"\\\(.*?\\\)|\\\[.*?\\\]|\$.*?\$", " @ ",s,flags=re.S)
    words = len(re.findall(r"[a-zA-Z]+(?:['-][a-zA-Z]+)*",s))
    return words,words+s.count("@")

print("part      before(prose,+math) after(prose,+math)")
rows = []
for name,(i,j),new in zip(("common","6.3(a)","6.7","6.11"),
                         ((1,0),(59,74),(235,254),(470,514)),parts):
    a,b = counts("\n".join(old[i-1:j])),counts(new)
    print(f"{name:9} {str(a):19} {b}")
    rows.append(a+b)
x,y,u,v = map(sum,zip(*rows))
print("total", (x,y), (u,v))
print("saved", (x-u,y-v))
