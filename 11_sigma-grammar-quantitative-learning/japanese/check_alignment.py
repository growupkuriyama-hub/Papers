"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "459e5328c2ef9d806ed00b877cf45d33e6833343", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': '91450701599025eb6f5f53a835cbe90cf28fbdeb', 'typing-motivation-en.tex': '116f0c303011ff86cc3178e985267c24727e4cdf', 'word-learning-en.tex': '7f8c4c76cd82b04579bd908b5b9aa0da9cebbea0', 'typing-lower-en.tex': 'a9bb6de7a23c2e90ae8e382d2e6f6000e43ab12e', 'typing-upper-en.tex': 'e6e94afa23c20d2edff90277aa2e0d99693b32fe', 'typing-diagnostics-en.tex': '260b6c06d22598834fd9e250f97227186ea25f34', 'typing-companion-en.tex': '1a15a09176d5c33b6f32b5c995610d8e22dea931', 'typing-examples-en.tex': '76ee3485827ca37d03753147bc1a73ad8bc89f6b', 'typing-sentinels-proof-en.tex': '306dcbfbcef37a8590eb8a6f97ac1f72036c06dc', 'typing-degree-en.tex': '819c0c162f8e8a32eda9048c60fe7e43f67a5229', 'typing-sentinels-en.tex': '4cb96a3c88bf1540ad2ae363e2d225fd8fea3e57', 'typing-slices-en.tex': 'c2689e72690f2040610fc4f0644650fc5b5a892d', 'typing-minimum-en.tex': 'b73de12931899f4db16c7bebf94e48fc4951f017'}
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
