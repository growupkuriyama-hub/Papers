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
source_inputs = {'typing-foreground-en.tex': '8320ec978ac5f8b132a8c753b51e44ff632b40a7', 'typing-motivation-en.tex': '170017c4887f0d6633dcb605e460f59ac9a6466f', 'word-learning-en.tex': '7e4fdeeedcf18efe7a7edc27f520fd02df47a580', 'typing-lower-en.tex': 'af139f17a3ae4740c594939b05a5e35ae9b9500c', 'typing-upper-en.tex': 'f6eb354b6464efae2f4a955ef2d563345cef08f1', 'typing-diagnostics-en.tex': '260b6c06d22598834fd9e250f97227186ea25f34', 'typing-companion-en.tex': '375df31e8b500ca1e45879efde6a8d8746f17496', 'typing-examples-en.tex': '76ee3485827ca37d03753147bc1a73ad8bc89f6b', 'typing-sentinels-proof-en.tex': 'a287c696748ae7145428cb05a3ee5fec960974ce', 'typing-degree-en.tex': '5b6efce23d76623fbf3d81d833f7a4394d19b741', 'typing-sentinels-en.tex': '0caa2d6748b4034f1ec19b97418bc69e88541466', 'typing-slices-en.tex': 'c2689e72690f2040610fc4f0644650fc5b5a892d', 'typing-minimum-en.tex': 'bcaff57250f7b77c3cd621c792037975a1918d7d'}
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
