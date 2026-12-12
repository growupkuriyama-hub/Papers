"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "7eb49f8384ebde87eaafcf1547abc49b024e94e7", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': 'bc45b1066170c742f9b78fbe5d6b49a7ae22cbfa', 'typing-motivation-en.tex': '4a68cf6e9282a3d8a92a44429d883c73d0174945', 'word-learning-en.tex': '28a9dd6e9a7e01eb836925781186c4207fee0366', 'typing-lower-en.tex': '614eb47feada29071e63e3a20b729d865265a84f', 'typing-upper-en.tex': 'd3e0b7fe43e7fcbe21eaa4dc0a364d65ead77642', 'typing-diagnostics-en.tex': '6cf931f756074a882f682c226be72039bc7f7d60', 'typing-companion-en.tex': '410da31c9d788e1149c1a11f188fbf5935798ce4', 'typing-examples-en.tex': '7400b3e59c0dc3cab2f3f1f05db2c5ef195d027b', 'typing-sentinels-proof-en.tex': '078af29bd496cb04b810c27b5f33c62f6519745f', 'typing-degree-en.tex': '56520c10f372c6f09d421e0d69f3a71ea53701d6', 'typing-sentinels-en.tex': 'c9417b7804625a322b695d882b960957e06cc3d4', 'typing-slices-en.tex': '7c790d317a71f12f8d1b8dd150e46b2ceaf990d8', 'typing-minimum-en.tex': '699f92a928125afb1c374799e8542d1fc7e5e57a'}
for filename, expected in source_inputs.items():
    data = (root.parent / filename).read_bytes()
    actual = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
    assert actual == expected, filename

def expand_inputs(path, base):
    return re.sub(r"\\input\{([^}]+)\}", lambda m: expand_inputs(base / m[1], base),
                  path.read_text())

en = expand_inputs(root.parent / "main.tex", root.parent)
jp = expand_inputs(root / "main_JP.tex", root)
for macro in ("label", "bibitem", "href"):
    pattern = r"\\" + macro + r"\{([^{}]+)\}"
    assert re.findall(pattern, en) == re.findall(pattern, jp), macro
pattern = r"\\ref\{([^{}]+)\}"
assert Counter(re.findall(pattern, en)) == Counter(re.findall(pattern, jp))
pattern = r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}"
assert re.findall(pattern, en) == re.findall(pattern, jp)
pattern = r"\\(begin|end)\{(theorem|maintheorem|lemma|proposition|corollary|definition|proof|example|remark|figure|table|equation|abstract)\}"
assert re.findall(pattern, en) == re.findall(pattern, jp)
pattern = r"\\\[(.*?)\\\]"
en_math, jp_math = (re.findall(pattern, text, re.S) for text in (en, jp))

assert len(en_math) == len(jp_math)
translations = (
    (r"\text{ある }i\text{ で }\eta_i\text{ が }p\text{ の接頭辞}", r"\eta_i\text{ is a prefix of }p\text{ for some }i"),
    (r"\pi_m\text{ が }p\text{ の真の接頭辞}", r"\pi_m\text{ is a strict prefix of }p"),
)
for a, b in translations:
    jp_math = [block.replace(a, b) for block in jp_math]
for a, b in (
    (r"\text{定数}", r"\mathrm{constant}"),
    (r"\text{非 LG}", r"\text{non-LG}"),
    (r"\text{否定射影}", r"\text{negated projections}"),
    (r"\text{含意}", r"\text{implications}"),
):
    jp_math = [block.replace(a, b) for block in jp_math]
assert [re.sub(r"\s+", "", m) for m in en_math] == [re.sub(r"\s+", "", m) for m in jp_math]
print(f"PASS: {en.count(chr(92) + 'label{')} labels, "
      f"{en.count(chr(92) + 'bibitem{')} bibliography entries, "
      f"{en.count(chr(92) + 'ref{')} refs, {len(en_math)} mathematical displays.")
