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
source_inputs = {'typing-foreground-en.tex': '55047af6a4c9a74f386edc64a9196f273420dcf3', 'typing-motivation-en.tex': 'a3621325c50eaff427ddd7c32410e83ee152a859', 'word-learning-en.tex': 'c625ccf01aec5114f02fae5b1bd33f5eceebb7c4', 'typing-lower-en.tex': '678cd10f60d02aa91ff96a6f2f6a2aafe1631dc9', 'typing-upper-en.tex': '8fcc6f33668249bb6d8dee06c3bc7e06afef830a', 'typing-diagnostics-en.tex': '3d7780f571e99dbbc414a2e7bb62b1358a415b24', 'typing-companion-en.tex': '1a15a09176d5c33b6f32b5c995610d8e22dea931', 'typing-examples-en.tex': '90bd4da4b694660ed9654b47a72b9a7c8ab6f1ba', 'typing-sentinels-proof-en.tex': '68e0ef9290acced9caf0b04b049369aec832ac5b', 'typing-degree-en.tex': '819c0c162f8e8a32eda9048c60fe7e43f67a5229', 'typing-sentinels-en.tex': '83bcad11afbdadaf74f9d7847a6967ed588178c0', 'typing-slices-en.tex': 'a145cc70ae8a0887bd196d46341ca0d18edbebf3', 'typing-minimum-en.tex': '9a0d21564d345da5b58b1c1134a0bbf1548fd1a3'}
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
