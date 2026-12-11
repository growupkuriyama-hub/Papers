"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "401bb3d5b3a9b0a6ca64de0863033c69771d5d84", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': 'd5e9d83b0009b542eaaa71653e692b44e3810dbe', 'typing-motivation-en.tex': '80d9c4c366e7de0b940c5df9089a1c64474a61f2', 'word-learning-en.tex': '631bdba18e0769d224fbee84265b45834f6ff0f5', 'typing-lower-en.tex': 'a7437591f8a92374db3665db5758ce25476ffed3', 'typing-upper-en.tex': 'fc2e9cf2992f6b073b7134a4df9017befbebef2e', 'typing-sentinels-en.tex': 'e2450cdd9f82e503d6f5fb9b3deb12a7012533a8', 'typing-sentinel-scales-en.tex': '9d3720c3f991c5c6abfe6f0692156db8995b0ec4', 'typing-slices-en.tex': '18c4c3402fe347fa6048ed8db5bde557189d4a5d', 'typing-minimum-en.tex': '10838c02e6e598ccc4b6d8e0f0ac1f3f11479c62', 'typing-companion-en.tex': 'c851eccbbe097e51eb126f01514fbffb00fff7fa', 'typing-diagnostics-en.tex': 'ae7b67b5c22a64c9359ff0cbc2dfaac197ad0d84', 'typing-examples-en.tex': '9dfc4280918f51b4aa1eb0851964a0976f13a832'}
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
