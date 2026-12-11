#!/usr/bin/env python3
"""Create a detached English proof preview. Does not compile or modify sources."""
from pathlib import Path
import argparse
import re
import shutil

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("baseline", type=Path, help="Paper 11 directory at eacee03")
parser.add_argument("output", type=Path, help="New temporary directory")
parser.add_argument("--report", type=Path, default=Path(__file__).with_name("REPORT.md"))
args = parser.parse_args()
root, out = args.baseline.resolve(), args.output.resolve()
report = args.report.read_text(encoding="utf-8")
if out.is_relative_to(root) or out.exists():
    parser.error("output must be a nonexistent directory outside the baseline")
parts = re.split(r"^### No\. (\d+) [^\n]+\n", report.split("\n## 3.")[0], flags=re.M)
frags = {int(parts[i]):parts[i+1] for i in range(1, len(parts), 2)}
if set(frags) != set(range(1, 12)):
    parser.error("expected all eleven entries in the report")
fence = re.compile(r'(?:\x60{3}|~{3})latex\n([\s\S]*?)\n(?:\x60{3}|~{3})')
def draft(i, n=0):
    return fence.findall(frags[i].split("#### (d)", 1)[1].split("#### (e)", 1)[0])[n]
out.mkdir(parents=True)
for f in root.glob("*.tex"):
    shutil.copy2(f, out / f.name)
def patch(file,start,end,new,after=None):
    p=out/file
    s=p.read_text()
    a=s.index(start,s.index(after) if after is not None else 0)
    b=s.index(end,a+len(start)) if end is not None else len(s)
    p.write_text(s[:a]+new.strip()+'\n\n'+s[b:])
def proof(file,label,i):
    p=out/file
    s=p.read_text()
    a=s.index(r'\begin{proof}',s.index(r'\label{'+label+'}'))
    b=s.index(r'\end{proof}',a)+len(r'\end{proof}')
    p.write_text(s[:a]+draft(i).strip()+s[b:])
proof('typing-lower-en.tex','lem:word',4)
proof('typing-lower-en.tex','thm:fibre-lower',3)
proof('typing-diagnostics-en.tex','prop:fibre-automaton',5)
proof('typing-diagnostics-en.tex','prop:fibre-test',10)
patch('typing-sentinels-proof-en.tex',r'\begin{proof}',None,draft(1))
proof('word-learning-en.tex','prop:text-learner',8)
patch('word-learning-en.tex',r'\begin{theorem}[Characteristic samples]',r'\begin{proposition}[A text learner',draft(9))
patch('typing-slices-en.tex',r'\paragraph{Suffix removal.}',None,draft(2))
patch('typing-upper-en.tex',r'\paragraph{Factorization and length bound.}','For an original nonterminal',draft(6))
patch('typing-upper-en.tex','For an original nonterminal',r'\input{typing-minimum-en.tex}',draft(2,1))
patch('typing-upper-en.tex',r'Theorem~\ref{thm:charsample} gives',r'\input{typing-sentinels-en.tex}',draft(11))
patch('typing-minimum-en.tex','We finish the proof of B',r'\paragraph{Completion of the proof',draft(7))
patch('typing-minimum-en.tex',r'\paragraph{Completion of the proof',None,draft(11,1).replace('4d_s+4','3d_s+4'))
patch('typing-sentinels-en.tex',r'\paragraph{Outline of the proof.}',None,r'''
\paragraph{Outline of the proof.}
Appendix~\ref{app:sentinels} finds repeatable positions in a long
pure derivation, then characterizes acceptance of positive powers
by their distribution period. Short codes represent large values.
An exchange between permutations of those codes bounds the number
of available scales, making either the pure yield or its period short.
''')
# No. 6 and No. 2 downstream explanatory glue; all changes in this temporary copy.
p=out/'typing-motivation-en.tex';s=p.read_text()
s=s.replace("Simon's factorization forests\nreduce the other types outside \\(K\\) to this case","repeated prefix types\nreduce the other types outside \\(K\\) to this case")
p.write_text(s)
p=out/'typing-degree-en.tex';s=p.read_text()
s=s.replace("Claim~1","the repeatable-position count")
s=s.replace("The two fixed transducer stages each multiply thickness by\n\\(O(N)\\), so the slice has \\(\\Gamma_0=O(\\Gamma^4)\\). The forest cut count",
            "The single transducer product multiplies thickness by\n\\(O(N)\\), so the slice has \\(\\Gamma_0=O(\\Gamma^3)\\). The bounded piece count")
s=s.replace('4d_s+2','3d_s+2').replace('4d_s+4','3d_s+4');p.write_text(s)

# Preview includes the eleven proposals above, not the additional two
# cross-entry lemmas. Keep all original bibliography entries.

def expand(p):
    return re.sub(r'\\input\{([^}]+)\}', lambda m:expand(p.parent/m[1]),p.read_text())
def count(p):return len(re.sub(r'\s','',expand(p)))

base_chars, proposed_chars = count(root/'main.tex'), count(out/'main.tex')
print(f"Non-whitespace characters, with TeX inputs expanded: {base_chars} -> {proposed_chars}")
print(f"Proportional estimate: {29 * proposed_chars/base_chars:.2f} pages")

