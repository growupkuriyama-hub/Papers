"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "1f4a854d838c754fde89029f155613aceab550ce", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': '74014dcdb3d70c9bf5ed229ce821117707fd99a4', 'typing-motivation-en.tex': '5b0ed91658cd7db1b7584e465388b63985da9f6d', 'word-learning-en.tex': '47888aad02d6c41e25da33d0d069f3d86ae0347d', 'typing-lower-en.tex': 'f6d13f98f2610507228a2b2bc342b01e32767222', 'typing-upper-en.tex': '42a3c47f31e7955a0d0394b423d19079894231c8', 'typing-sentinels-en.tex': 'ff6605e772d1fa234019f99d92afa77600598394', 'typing-sentinel-scales-en.tex': 'a4971e049b12d43727e4afe350d27847699ff8e3', 'typing-slices-en.tex': '3d1bd403d0004a9a0f8685d2f87ba9742f327a23', 'typing-minimum-en.tex': 'ea3376c3616c2a1d2c051e01c9126abddf451d6f', 'typing-companion-en.tex': 'e7f38de9e9683c31df5e3317eaed3af05b6d046d', 'typing-diagnostics-en.tex': '10c494068ce1e50e42b7a1e81bbdc8ebe6425a15', 'typing-examples-en.tex': '27771a702e070436f15316dbfb96e35321be7db8', 'typing-degree-en.tex': 'e8a011a3736f100593954e2e48240e180ae81672'}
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
