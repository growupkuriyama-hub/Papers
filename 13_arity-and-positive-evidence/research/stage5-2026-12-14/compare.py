"""Run from the paper directory, with the starting revision available."""
import re
import subprocess
from pathlib import Path

base = 'a4bc8195d21faa57b67f249821191bcccaa4129f'
for sub in ('', 'japanese/'):
    for name in ['period.tex', 'degree.tex']:
        fn = sub + name
        old = subprocess.check_output(['git','show',base+':./'+fn], text=True)
        new = Path(fn).read_text()
        def statements(t):
            return re.findall(r'\\begin\{(lemma|proposition|theorem|corollary)\}(.*?)\\end\{\1\}',t,re.S)
        assert statements(old) == statements(new)
        def counts(t):
            return len(t.split()), sum(len(s.split()) for s in
                re.findall(r'\\begin\{proof\}(.*?)\\end\{proof\}',t,re.S))
        print(fn, 'unchanged statements',len(statements(old)))
        if not sub:
            print('whitespace counts (section, proofs)', counts(old), counts(new))
