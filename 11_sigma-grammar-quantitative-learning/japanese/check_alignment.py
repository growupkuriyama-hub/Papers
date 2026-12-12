"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "e7a7a6fad30d2cf07d988711b3a2368756cdbc48", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': '8320ec978ac5f8b132a8c753b51e44ff632b40a7', 'typing-motivation-en.tex': '170017c4887f0d6633dcb605e460f59ac9a6466f', 'word-learning-en.tex': '4e57a2711aa8828843dcb70c0b9aa6f7fbc1bf88', 'typing-lower-en.tex': '3a33e2d75671c8627d616ac56f6559cbefa93479', 'typing-upper-en.tex': 'c75ff0740d157189bddd041abddead2c050cfcad', 'typing-diagnostics-en.tex': '260b6c06d22598834fd9e250f97227186ea25f34', 'typing-companion-en.tex': 'd39ccfa73fa5c2856d45805e18ec70321abb5262', 'typing-examples-en.tex': '76ee3485827ca37d03753147bc1a73ad8bc89f6b', 'typing-sentinels-proof-en.tex': 'a287c696748ae7145428cb05a3ee5fec960974ce', 'typing-degree-en.tex': 'acea76537ec54fc4558be5c1f68948f3a5342d42', 'typing-sentinels-en.tex': 'abc8cd198f8d39a6984d122af513a8205f8b8f31', 'typing-slices-en.tex': '05f393e7b53269b462924d8d18dcbfe06d2becf6', 'typing-minimum-en.tex': '3868f998b2624a3166c31f3269a69eb8c0f55073'}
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
