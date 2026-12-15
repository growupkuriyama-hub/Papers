"""Build a research copy only. Usage: python assemble.py PATH_TO_PAPER NEW_DIRECTORY"""
from pathlib import Path
import hashlib
import sys

here = Path(__file__).resolve().parent
src, dest = map(Path, sys.argv[1:])
sha = {
    'main': '498523d471a945bdf0077d9b6b4e23299fd19a77',
    'classification': '13290c25b4a582b52be5712bbd0a4391d2e92175',
    'growth': 'dc9b5271eeb955d050d6472e5d6a7015ea3466c5',
    'completion': 'cd98ea5a10aa0f23bd8716a9ba8f9c4ff9375768',
    'period': 'f52294ca0b5d1f8b2a9006dfd4f12a37ff966212',
    'obstruction': '763b2cbe3bad5db2f552be17a499dff75e9ae2ea',
    'learning': 'd583a2b286bcb61c611eb956a7cb5fc98d343c28',
    'comparison': 'b03f887a9ac4e7052dc8ead0d80fcc48f094031f',
    'references': '291f9b3e3d17cf52baad64990612671b709836a6',
}
def part(name):
    return (here / ('CANDIDATE-' + name + '.tex')).read_text(encoding='utf-8') + '\n'
def cut(t, a, b, v):
    i = t.index(a)
    return t[:i] + v + t[t.index(b, i+len(a)):]
def sub(t,a,b):
    if t.count(a)!=1:
        raise ValueError(a)
    return t.replace(a,b)
m = {}
for name,h in sha.items():
    raw = (src / (name+'.tex')).read_bytes().replace(b'\r\n',b'\n')
    if hashlib.sha1(b'blob %d\0'%len(raw)+raw).hexdigest()!=h:
        raise ValueError('Different base: '+name)
    m[name] = raw.decode('utf-8')
m['main']=sub(m['main'],r'\date{}',r'\date{Stage 8 research draft --- alternative proofs, not for submission}')
s=m['classification']
s=cut(s,'M6 &', 'M13 &',r'''M6 & Lemma~\ref{lem:period}: powers in a shortest completion & M1, M2, M4, Lemma~\ref{lem:weight} & CFG exchange\\
M7 & One long return and the one-hole bound & M6, \cite{BPR} & finite states\\
''')
s=s.replace('M6--M12','M6--M7').replace('M13','M8').replace('M14','M9')
s=s.split(' The comparison argument at one hole')[0]+'\n'
s=s.replace('of their '+r'\(m\)'+"'s",r'of their \(\mu(\pi)\) values')
s=s.replace('the least length that any learner must see for each rule','the shortest available use of each rule, maximized over rules')
s=cut(s,r'\begin{corollary}[A test of regular languages]', 'Thus asking for',part('automata'))
s=cut(s,' Modules M3, M6 and M7',r'\begin{table}', '\n\n')
s=s.replace(r'& \cite{BPR} & finite semigroups',r'& \cite{BPR,Pin2025} & finite semigroups')
s=s.replace(r'M6, \cite{BPR} & finite states',r'M6, Theorem~\ref{th:pair} & finite states')
s=s.replace(r'Corollary~\ref{cor:intrinsic} and Section~'+r'\ref{sec:decision} use them but are not used by them.', r'Theorem~\ref{th:pair} is used for the one-hole proof. Section~'+r'\ref{sec:decision} is independent of the completion bounds.')
s=sub(s,'The same condition governs the',r'''Theorem~\ref{th:pair} detects failure by two simultaneous loops and
a reset in a pair of states, in quadratic time for a fixed alphabet.
Proposition~\ref{prop:path} identifies the exact regular language
whose growth is being tested. The same condition governs the''')
m['classification']=s
m['growth']=cut(m['growth'],'Represent '+r'\(t\) faithfully',r'\begin{lemma}[Restricted tests]',part('ideals')).replace('lem:idem}(b)','lem:idem}')
s=m['completion']
s=cut(s,r'\paragraph{Idea.}',r'\begin{lemma}[Moving powers]',r'''We cut the derivation tree at each possible prefix of its
depth-first letter order. We show that each cut has a short record
determining its position up to an additive error of $2HT$.

''')
s=cut(s,r'\begin{lemma}[Postorder',r'\paragraph{Collecting',part('cuts'))
s=cut(s,r'By Lemmas~\ref{lem:savings}', 'Counting the letters written',r'''By Lemma~\ref{lem:equal} each record serves at most $2HT+1$
cuts. Thus $n\le(2HT+1)N_{\mathrm{rec}}$.
''')
s=sub(s,r'H T(1+r_G N_{\mathrm{rec}})',r'H (T+r_G (2HT+1) N_{\mathrm{rec}})')
m['completion']=s
m['period']=part('period').split(r'\paragraph{A single long return')[0]+part('return')
s=cut(m['obstruction'],r'\subsection{Keeping',r'\subsection{The missing',part('code'))
s=cut(s,'The CFG size in rules','by using unary branches.',r'''Put $b=\ell_\omega+|\Xi|$. There are $O(n)$ rules of
constant written size, and the shortest nonterminal yields have
length at most $(2n+1)b$
''')
m['obstruction']=s
s=cut(m['learning'],r'\subsection{The same tests',r'\subsection{Forcing',part('lift'))
s=s.replace('reduced tests','inverse lift').replace('module M14','module M9')
s=cut(s,'The ordinary learner looks', 'Use Yoshinaka',r'''The operator looks for the two sentences themselves.
At two or more holes we will first enlarge the finite data.

''')
s=cut(s,r'Let \(\psi\) preserve', 'On data', '')
s=s.replace(r'\psi(x)', 'x').replace(r'{\psi}(E[x]),\,\psi(E[z])',r'E[x],\,E[z]')
s=s.replace(r'\psi(E_X[x_X]),\qquad {\psi}(E_X[\varphi(x_{Y_1},\ldots,x_{Y_k})]).',r'E_X[x_X],\qquad E_X[\varphi(x_{Y_1},\ldots,x_{Y_k})].')
s=cut(s,' Here we used', 'Conversely', '\n\n')
s=s.replace(r'For \(\psi=\mathrm{id}\) and yield names','For yield names')
s=s.replace(r'For \(\psi=\mathrm{id}\) use','Use').replace(r'With \(\psi=\mathrm{id}\) the link','The link')
m['learning']=s
s=cut(m['comparison'],'As in the exponent',r'\end{proof}',part('boolean'))
s=s.split(r'\section*{Declaration')[0] + r'''
\appendix
\section{Alternative implementation of the ordinary tuple operator}
''' +part('yoshinaka')
m['comparison']=s+part('complexity')
m['references']=sub(m['references'],r'\end{thebibliography}',r'''\bibitem{GKRS}
P.~Gawrychowski, D.~Krieger, N.~Rampersad and J.~Shallit.
Finding the Growth Rate of a Regular or Context-Free Language in Polynomial Time.
\emph{International Journal of Foundations of Computer Science}
21 (2010), 597--618.
\bibitem{KMT}
M.~Kr\"otzsch, T.~Masopust and M.~Thomazo.
On the Complexity of Universality for Partially Ordered NFAs.
\emph{MFCS 2016}, LIPIcs 58, 61:1--61:14.
\href{https://doi.org/10.4230/LIPIcs.MFCS.2016.61}{doi:10.4230/LIPIcs.MFCS.2016.61}.
\end{thebibliography}''')
for n in m:
    m[n]=m[n].replace('module M13','module M8').replace('module M14','module M9')
dest.mkdir(exist_ok=False)
for name,v in m.items():
    (dest/(name+'.tex')).write_text(v,encoding='utf-8')
