"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "ba9d8080aaec90589499d62f697f68fe6bd1a181", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-unary-en.tex': 'c1842826eda6b3c2e4509b01ebff362ea18bea75', 'typing-lower-en.tex': 'dced4d69ce55baab6a8b533374ef038a6508ef3e', 'typing-upper-en.tex': 'a2b39a8db388505dd2f00bff359d374d7a30b0f9', 'typing-diagnostics-en.tex': 'ae7b67b5c22a64c9359ff0cbc2dfaac197ad0d84', 'typing-stable-en.tex': '5b24dada780f77b8121aff9de3b8b70a39ff2cf6', 'typing-minimum-en.tex': 'ae945025bbfdba37afd82b8fb799d9aed04af177', 'typing-examples-en.tex': 'd2e18c4124ab36d956967c1b0abbfeebb51016c7'}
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
