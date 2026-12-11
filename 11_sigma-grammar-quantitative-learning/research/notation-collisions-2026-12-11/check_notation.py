"""Scoped regression checks for the notation audit and the worked cut."""
import re
from pathlib import Path

root = Path(__file__).resolve().parents[2]
pairs = {"foreground": "introduction", **{k: "typing-" + k for k in (
    "motivation", "lower", "upper", "sentinels", "sentinels-proof", "sentinel-scales",
    "slices", "minimum", "diagnostics", "companion", "examples", "degree")}}
pairs["word-learning"] = "word-learning"


def load(stem, target):
    if target == "ja":
        path = root / "japanese" / "sections" / (pairs[stem] + ".tex")
    else:
        source = stem if stem == "word-learning" else "typing-" + stem
        path = root / (source + "-en.tex")
    text = path.read_text()
    spans = re.findall(r"\\\((.*?)\\\)|\\\[(.*?)\\\]|(?<!\\)\$(.*?)(?<!\\)\$", text, re.S)
    return path, "\n".join("".join(span) for span in spans)


required = {
    "word-learning": (r"\mathcal F", r"\varphi", r"\Pi", r"\widetilde X",
                      r"\chi_{\widetilde X}", r"N_{\widehat s}", r"R_{\widehat s}",
                      r"\tau_*", r"\mathbf{1}_{\sharp}"),
    "lower": (r"\llf", r"\kappa", r"\kappa_0", r"[\alpha_2>\kappa_0]",
              r"\pi_1", r"\pi_2", "w_1", "w_2", "Y_i", r"\Pi"),
    "sentinels": (r"\Psi", r"q_{\mathsf S}", r"\bar\tau"),
    "sentinels-proof": (r"\Psi", r"\gamma", r"\delta_0", r"\rho", r"\pi_1",
                  r"\nu_0", r"\ell_-", r"\ell_+", r"\bar\tau"),
    "sentinel-scales": (r"\eta", r"\mu", r"\mu_1", r"\ell_z", r"\ell_{\mathrm{sen}}", r"\delta_{\mathrm c}"),
    "slices": (r"\Delta", "u_0", "v_0", r"\bar\tau", "m_0"),
    "minimum": (r"\Gamma", r"\tau_0", "d_s", "y_m", r"\varepsilon_\xi"),
    "diagnostics": ("k_*", "|v_e|", r"\mathcal Q", r"\mathsf S_0"),
    "degree": (r"\Gamma", r"\Gamma_0", "d_s", r"\bar\tau", r"\delta_0"),
    "examples": (r"\kappa", r"\kappa_0", "187", "640", r"\llf"),
}
forbidden = {
    "lower": (r"\bD\b", r"\bx_[12]\b", r"\\lu\b", r"\b[UV]_[in0]\b", r"\\mathbf\{1\}_\{[ab]>"),
    "word-learning": (r"\\mathcal\s*K\b", r"\b[nr]_\{\\widehat s\}", r"\[d\]"),
    "sentinels": (r"\\Omega\b", r"\bd_0\b", r"\b[pq]_0\b"),
    "sentinels-proof": (r"\\Omega\b", r"\\sim_\\ell", r"\bd_0\b", r"\b[pq]_0\b"),
    "sentinel-scales": (r"\\Omega\b", r"\bd_0\b", r"\b[pq]_0\b", r"\bL_1\b", r"\\delta'"),
    "slices": (r"\bD\b", r"\b[ pq]_0\b", r"\bM_0\b", r"blk\}\(z"),
    "minimum": (r"\bE_i\b", r"\bT_0\b", r"\bk_s\b"),
    "diagnostics": (r"\bd_e\b", r"\\mai_", r"\bQ\b"),
    "degree": (r"\bk_s\b", r"\bd_0\b", r"\bT_[12]\b"),
}

for lang in ("en", "ja"):
    for stem in pairs:
        path, math = load(stem, lang)
        for expected in required.get(stem, ()):
            assert expected in math, (path, expected)
        for obsolete in forbidden.get(stem, ()):
            assert not re.search(obsolete, math.replace(r"\mathcal Q", "")), (path, obsolete)
        if stem not in {"word-learning", "foreground"}:
            assert not re.search(r"(?<![A-Za-z])D(?![A-Za-z])", math), (path, "D outside data scope")

kappa, offset = 64, 52
positions = set(range(offset, 640, kappa))
def ceil_div(a, b):
    return -(-a // b)
for a in range(641):
    for b in range(a, 641):
        m = ceil_div(b - offset, kappa) - ceil_div(a - offset, kappa)
        assert m == sum(a <= pos < b for pos in positions)
        a1, a2 = a % kappa, b % kappa
        assert b-a == m*kappa+a2-a1-kappa*(int(a2 > offset)-int(a1 > offset))
assert 3*64+53-58 == 187 and (3*2**2-2)*kappa == 640
print("PASS: scoped EN/JA notation checks; all cuts in the length-640 worked example.")
