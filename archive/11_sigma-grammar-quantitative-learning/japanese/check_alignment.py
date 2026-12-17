"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "be27d536a5fb238c2126c630e5c8edc22011cba8", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': '8320ec978ac5f8b132a8c753b51e44ff632b40a7', 'typing-motivation-en.tex': 'f8b157900186d81de34c18e61e5834f12ea9281e', 'word-learning-en.tex': '4e57a2711aa8828843dcb70c0b9aa6f7fbc1bf88', 'typing-lower-en.tex': '7f87cdbb3a5fab37e3a0336f24e5782e459ae0b2', 'typing-upper-en.tex': 'eb65283ce1bc86efdc9178336db864d59a76ab77', 'typing-sentinels-en.tex': 'ca36c5a12e9812729c9dc42faa22c7a8499462c8', 'typing-minimum-en.tex': '9982386740710bfd7a96d7404f1d37ae7e2e9454', 'typing-diagnostics-en.tex': '260b6c06d22598834fd9e250f97227186ea25f34', 'typing-companion-en.tex': 'd39ccfa73fa5c2856d45805e18ec70321abb5262', 'typing-examples-en.tex': '8afb4d3ca51acc87a1a9de75df7a09a2ac819aaa', 'typing-lower-proof-en.tex': 'b95cf0772aaf2fac612edc910c64d2a73d67b8aa', 'typing-sentinels-proof-en.tex': 'efe713d89b6afc6cb9ab949b05304d59294c5421', 'typing-degree-en.tex': 'b09d201300b25ed3589693283a36a9a3eefc468d'}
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
