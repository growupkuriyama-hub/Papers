"""Check structural alignment of the Japanese edition against its pinned English source."""
import hashlib
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_bytes()
source_blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
assert source_blob == "e4cd1f00e146740a215ea142d45991bb4dd0e2c9", (
    "English source has changed; resynchronize the translation or check out its pinned source"
)

# Pin split English proof sources as well as the main TeX blob.
source_inputs = {'typing-foreground-en.tex': '267f0cafe1628e5ad8bdb7d7e955d2815a4d42a2', 'typing-motivation-en.tex': '7a5131c1e60018d79d58e428f371ae19f9c14e97', 'word-learning-en.tex': '137fae7b08215d856b5aea0998e5851838f54db1', 'typing-lower-en.tex': '7b28bd77a821a8ad7b073f3feb7d7f1406cc68da', 'typing-upper-en.tex': '0513e26628a1be087ee2259f10dbad409940bdc9', 'typing-sentinels-en.tex': 'c6faedaf78abccf012e32c81eed2480b10be40e4', 'typing-sentinel-scales-en.tex': '507a70ae4b9b05bba4aa7ec1799efff15ef169b5', 'typing-slices-en.tex': '6c8b5ffdaf52f685e7a9fb51774ea60200758801', 'typing-minimum-en.tex': 'b45617628b924ab7ffc63b4515d5225a0eb3363d', 'typing-companion-en.tex': '410da31c9d788e1149c1a11f188fbf5935798ce4', 'typing-diagnostics-en.tex': 'd3e81fa5799386a9ae4f73fe6a9e2c328c6d96ee', 'typing-examples-en.tex': '08a5322d660ddc7d67431bc112172231aa403a0b', 'typing-degree-en.tex': '73e8e2253169531a132b8dc44caae181800892af'}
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
