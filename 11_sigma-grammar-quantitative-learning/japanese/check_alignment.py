"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "b07dd9d4e4e057180024cee6bd8d465a4f7051d1", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': '0120a9923259faa401652af4a36f2d36638d63a4', 'typing-motivation-en.tex': '8c4ec7ec9e81cd7061d4263863a181a44d188f2d', 'word-learning-en.tex': '6402edd2f69a883201d81f02322974bdec61ad88', 'typing-lower-en.tex': 'cbab190f8b8dd61eb497b22a7d2e628422a54dba', 'typing-upper-en.tex': 'ed5bbcca85494b738a3d8bdb9aacc2486cc9dd7c', 'typing-diagnostics-en.tex': '189c3f1b460ed96efaf4f7ff876174d2160ecc23', 'typing-companion-en.tex': '1a15a09176d5c33b6f32b5c995610d8e22dea931', 'typing-examples-en.tex': '90bd4da4b694660ed9654b47a72b9a7c8ab6f1ba', 'typing-sentinels-proof-en.tex': '68e0ef9290acced9caf0b04b049369aec832ac5b', 'typing-degree-en.tex': '819c0c162f8e8a32eda9048c60fe7e43f67a5229', 'typing-sentinels-en.tex': '83bcad11afbdadaf74f9d7847a6967ed588178c0', 'typing-slices-en.tex': 'b0a00ff910d2be06295cdf04b6f3be017a2314fc', 'typing-minimum-en.tex': 'aebdcb92488fcb34a5a7b0f45baaec0d457fae34'}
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
