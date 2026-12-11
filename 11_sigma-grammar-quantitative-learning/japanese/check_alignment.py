"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "d775f5de3ed800cb1a0e3050ab6055f3988d39eb", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': '245b5ab0a77262f124ef22bc1cd99e6a0333934a', 'typing-motivation-en.tex': '87c58a84c0f4f3264e0d6437fea0ae39b17182a7', 'word-learning-en.tex': '3164cae3ea3d26ac9c96dd51e8c4b2ea7c5d5644', 'typing-lower-en.tex': '423548592815a76d41885c7774c80b2d19b30d4a', 'typing-upper-en.tex': '021483e25e830244bb9e838d2e521a00e91424d1', 'typing-sentinels-en.tex': 'db61818becd052f87045386db20ce01de7d9d2d4', 'typing-sentinel-scales-en.tex': 'fa60c6e881e8a6c35ef4d71b128a2fc20144ea0a', 'typing-slices-en.tex': '7bc2eddcf45fd79d67fe0bc62f7865be1df4aee0', 'typing-minimum-en.tex': 'e487e1b68ef9e4e2be306c713c63ae5940d207d4', 'typing-companion-en.tex': '4a1dc0b569ebcac221dd4d1d6782f05a6589bbdb', 'typing-diagnostics-en.tex': '887e6b45ce651f4fe84e436f8be813f334fdb377', 'typing-examples-en.tex': '94567597675ad534fa9c2ad25842990603f537b2', 'typing-degree-en.tex': 'e8a011a3736f100593954e2e48240e180ae81672'}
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
