"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "e8389a7f0471c48da6d3ed6ad93e186f1fcbd758", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': '267f0cafe1628e5ad8bdb7d7e955d2815a4d42a2', 'typing-motivation-en.tex': '13d9a47220911f73d6b768e5d8b34a3681b06801', 'word-learning-en.tex': '137fae7b08215d856b5aea0998e5851838f54db1', 'typing-lower-en.tex': '9ba892b83cd253f2c5b3de7f5f3fb4ca976d276d', 'typing-upper-en.tex': '732fe0ab204403ba19bf63fd710d09c21b8a1814', 'typing-diagnostics-en.tex': 'd3e81fa5799386a9ae4f73fe6a9e2c328c6d96ee', 'typing-companion-en.tex': '410da31c9d788e1149c1a11f188fbf5935798ce4', 'typing-examples-en.tex': '8df52abd4f11471e5dde1d8238ba4f0d4b200d61', 'typing-sentinels-proof-en.tex': '53ff6df6c5613942da792a3e7382ff6ab028101e', 'typing-degree-en.tex': '73e8e2253169531a132b8dc44caae181800892af', 'typing-sentinels-en.tex': 'a582171e23146dca53667408c4b6e3707405416a', 'typing-sentinel-scales-en.tex': '5b11d7b30ba53f95b6bfc7742db56fca02b1be93', 'typing-slices-en.tex': 'b9e595f50d705f22be7358acf53ceb8657523654', 'typing-minimum-en.tex': 'b45617628b924ab7ffc63b4515d5225a0eb3363d'}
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
