# ===== 00_PROGRESS.md =====
# Round 6 — 下界側：二元の conjunctive context と可換冪等 observer

日付: 2026-12-06（Claude）。ユーザー指示「続けてください」に基づく。Round 5 の次の手がかり（下界側の探索）を実施。

## 結果（main.tex、29 頁、警告なし）
- **Proposition 5.21（新、§5.6 の Prop 5.20 の後）**：二元集合 S = {p,p'} 上の conjunctive context の有無は q の多項式時間で判定できる。
  2-context の写像 u∘g(…v1 x…v2 y…) で、v_i は (p,p') の像の対だけが効き、それは基本平行移動を両座標に同時に当てる探索（≤ q² 状態）で尽くせる。
  u の存在は (a,b1,b2,b3) から (p,p',p',p') への到達可能性（≤ q⁴ 状態）。平行移動モノイドを列挙しなくてよい（9 元では 7 万元あった）。
  商の conjunctive context は原像で持ち上がる、という注意も追加。
- Σ_3 の指数的 observer 18606 個のうち 18582 個は二元上の context を持つ（残り 24 個は S = B が必要）。
  分類器のラベル（abs/rel）は最初に見つかった証明書の種類で、「相対のみ」の意味ではない点に注意（論文の 18582/24 は round1 の別集計）。
- **§5.8「Commutative idempotent observers」（新）**：Proposition 5.25（計算機援用）：4 元以下の可換冪等 observer は
  「P ⇔ quasigroup」、そうでなければ conjunctive context あり。3 元で P は −x−y のみ、4 元では 4096 個すべて指数
  （4088 個は二元 context、8 個は 3 元類を持つ合同の商が 2 元半束）。予想：有限の可換冪等 observer は P ⇔ quasigroup。
- Open Problem 7.1 に試験例として可換冪等の族を追記。付録 (xx)。

## 計算（tools/、results/）
- `mixed.py`：判定可能な十分条件（各層が完全な項条件でアーベル、または消約的）。
- `exp_leftq.py`：左 quasigroup（各行が置換）4 元 1000 個：P 13 / E 987、P は全て混合列あり。可換冪等 4 元 1000 個、5 元 300 個：全 E。
- `exp_commidem_all.py`：可換冪等 4 元全 4096：全 E（分類器）。`exp_ci4_ecert.py`：二元 context 4088、商経由 8。
- `exp_ci_semilattice.py`：二元部分集合上の半束多項式（3 元・4 元全数）。
- `conj2.py`（二元 context 探索）、`ecert.py`（商・部分代数への再帰）、`exp_two_section3.py`（Σ_3 で P には一度も発火せず、E の 18582 に発火）。
- `exp_ci_survey.py`：5 元 3000、6 元 1000 の無作為可換冪等表：全て二元 context（quasigroup は含まれず）。
- `exp_ci_ext2.py` / `exp_ci_ext_sections.py`：Z3 の Steiner quasigroup の自分自身による 9 元拡大 20 個：κ_ϑ = ∞、混合列なし、
  全て二元 context あり（E）。κ_D は 3 個で ∞ を確認（全 20 個の計算は `exp_ci_ext_kappaD.py` で実行中/結果は results）。
  9 元で完全分類器は平行移動モノイドが約 7 万元となりメモリ不足で停止（スクリプト削除）。

## 未解決
- 可換冪等の予想の証明（部分代数・商による帰納だけでは「真部分代数も真商も quasigroup だが全体はそうでない」場合が残る）。

# ===== main.tex =====
```latex
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{array}
\usepackage{hyperref}

\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{example}[theorem]{Example}
\newtheorem{problem}[theorem]{Open Problem}

\newcommand{\A}{\mathcal A}
\newcommand{\B}{\mathcal B}
\newcommand{\C}{\mathcal C}
\newcommand{\T}{T_\Sigma}
\newcommand{\D}{\mathrm D}
\newcommand{\hole}{\square}
\newcommand{\Sub}{\mathrm{Sub}}
\newcommand{\size}[1]{|#1|}
\newcommand{\nrm}[1]{\|#1\|}

\title{Polynomial and Exponential Witness Bounds for Tree Grammars\\
under Finite-Algebra Typing}
\author{Takayuki Kuriyama}
\date{Research draft --- December 5, 2026}

\begin{document}
\maketitle
\begin{center}
\small Working draft (round~1). Novelty relative to the literature is not
yet fully audited. The disclosure of AI assistance will be fixed according
to the policy of the eventual venue.
\end{center}

\begin{abstract}
We study positive-data distributional learning of regular tree languages
when substitutability is required only between subtrees that have the same
value under a fixed homomorphism $h$ into a finite $\Sigma$-algebra (a
\emph{finite observer}). We measure the total number of nodes of a
characteristic sample. We prove four groups of results. (i) If every operation of
the observer is a \emph{linear word operation} over a finite group (each
argument occurs once, under an endomorphism or anti-endomorphism, between
constants; over an abelian group these are exactly the affine maps), then
every typed representative is polynomial in the size of the grammar and its
untyped thickness $\theta$. The proof uses ordered zero-product blocks
(Davenport-constant arguments in the abelian case) on antichains of a
minimal derivation. (ii) A set-driven reconstruction operator, defined from
the observer alone, is sound and monotone on the typed-substitutable class
and has characteristic samples of total size at most
$(N+P')N(1+r\tau)$, where $N$ and $P'$ count the states and rules of the
typed refinement and $\tau$ is the typed thickness; for linear group
observers this is $O(\nrm G^3(\theta+1))$ at fixed signature and observer.
(iii) For the two-element observer with $f^{\A}=\land$ there are targets
with grammars of size $O(n)$ and $\theta=n+1$ for which every characteristic
sample of every set-driven learner with characteristic samples on the
class, and every locking sequence of every learner that identifies the
class, contains a tree with $2^{n+1}-1$ nodes. Replacing $\land$ by
$\oplus$ on the same carrier and signature gives polynomial data. (iv) For
two-element observers on an arbitrary signature we obtain a complete
dichotomy: typed representatives are polynomial, and characteristic data are
polynomial for some (equivalently, for our) learner, iff all operations are
affine over $\mathbb Z_2$; otherwise every learner needs exponentially large
data on targets with compact grammars of linear thickness. More
generally, every finite observer with a \emph{conjunctive context} (a
two-hole context whose value lies in a set $R$ iff both arguments do) forces
exponential data for every learner; conversely, cancellation numbers, cost
rankings and congruences give polynomial bounds, and so does every
observer with a chain of congruences whose layers satisfy an ordered term
condition for linear polynomials or are cancellative; this covers
solvable algebras (in the sense of commutator theory), groups, quasigroups,
and mixtures of these. For all $19683$ observers
on three elements with one binary operation and all constants these
criteria decide every case, so there polynomial data are equivalent to the
absence of a conjunctive context, and to solvability. For semigroup
observers of any size (an associative binary operation and all constants)
polynomial data are equivalent to the absence of a conjunctive context and
to $S$ being a local group. The lower bounds come from
bottom-up deterministic grammars satisfying a backward condition on rules
(a role lemma), which makes the target languages substitutable outright.
\end{abstract}

\section{Introduction}

Distributional learning reconstructs a grammar from positive data by
identifying substructures that occur in a common context. For substitutable
context-free languages Clark and Eyraud gave a polynomial characteristic set
\cite{ClarkEyraud2007}; Yoshinaka formulated the method for general
$\Sigma$-grammars, where substitutable languages are identifiable in the
limit from positive data \cite[Theorem~1]{Yoshinaka2015}, and Kasprzik and
Yoshinaka adapted it to simple context-free tree grammars
\cite{KasprzikYoshinaka2011}. These results are qualitative in our sense:
they show that a characteristic set exists and has polynomially many
elements, but they do not separate the \emph{size} of the data from the
algebraic structure that controls which substructures may be compared.

Companion work \cite{KuriyamaTCS1,KuriyamaClass} studies strings typed by a
fixed finite semigroup: substitutability is required only between factors of
equal type, and at the level of pseudovarieties, the total length of characteristic samples
is polynomial in the size and thickness of every reduced grammar exactly for
typings into local groups, while individual typings show a finer,
combinatorial boundary.
The present paper begins the corresponding theory for ranked trees and
finite $\Sigma$-algebras. Trees introduce a feature absent from strings:
branching. A typed representative may have to fix the values of many
independent subtrees at once, and the observer's operations decide whether
those values can be traded against one another.

\paragraph{Contributions.}
All results concern regular tree grammars (RTGs), expanded node counts, and
a fixed finite observer.
\begin{enumerate}
\item \emph{Representatives} (Section~\ref{sec:rep}). For linear group
observers the typed thickness satisfies
$\tau\le\theta+(\kappa-1)\mu(1+(r-1)\theta)$, where $\mu\le mq$ is the
number of realized typed pairs, $r$ the maximal arity, and $\kappa$ is the
Davenport constant of the group in the abelian case and its order in
general (Theorem~\ref{thm:A}). For two-element observers we obtain a
dichotomy: polynomial if every operation is affine over $\mathbb Z_2$, and
an explicit exponential family otherwise (Theorem~\ref{thm:D}).
\item \emph{Transfer to data} (Section~\ref{sec:learn}). A typed version of
the substitutable-language learner is sound and monotone; characteristic
samples built from the typed refinement of any grammar have total size
$\le(N+P')N(1+r\tau)$ (Theorem~\ref{thm:charsample}). This part is close to
a direct specialization of \cite{Yoshinaka2015}; we include it to make the
quantitative transfer self-contained.
\item \emph{A learner-independent exponential lower bound}
(Section~\ref{sec:lower}). For the observer $(\{0,1\},\land)$ with a
constant unary symbol, the language of trees whose leaves all lie at depth
$n$, and the same language minus the all-$b$ complete binary tree, are both
in the class; every characteristic sample (for every set-driven learner
with characteristic samples for both) and every locking sequence (for every
learner identifying both) contains that tree (Theorem~\ref{thm:C}). The
argument is the tree version of the rare-type argument of
\cite{KuriyamaClass}; what is new is the family, which needs only one
leaf letter of the identity type, a situation that is polynomial for
strings \cite[Theorem~B]{KuriyamaClass}. A second family, in which marker
leaves give every position a unique role, removes the unary symbol
(Theorem~\ref{thm:C2}), so the observers $\land$ and $\oplus$ on
$\{a,b,f\}$ separate characteristic data as well as representatives.
\item \emph{A dichotomy for characteristic data} (Section~\ref{subsec:dichotomy}).
A role lemma (Lemma~\ref{lem:role}), essentially the context property of
zero-reversible tree automata \cite{Sakakibara1992,LopezSempereGarcia2004},
shows that every bottom-up deterministic RTG in which two rules with the
same left-hand side and symbol differ in at least two argument positions
generates a substitutable language. With it we
build, for each of the eight non-affine binary operations, a family of
compact grammars with a unique exponentially large rare tree. For
two-element observers this yields: polynomial characteristic data, for some
learner, iff polynomial typed representatives iff all operations are
affine. We prove this first for $\{a,b,f\}$ with explicit constants
(Corollary~\ref{cor:dichotomy}) and then for every signature, starting the
level structure from a tall rare tree so that marker ground terms cannot
collide with level trees (Corollary~\ref{cor:general}).
\item \emph{Beyond two elements} (Sections~\ref{subsec:criteria}
and~\ref{subsec:conj}). Conjunctive contexts give exponential lower bounds
for every finite observer. On the other side, a congruence satisfying an ordered
term condition for linear polynomials (abelian congruences in the sense of
commutator theory, and the layers of group-word extensions) preserves
polynomial bounds (Theorem~\ref{thm:abelian}), so every sequentially
solvable observer, in particular every solvable one and every linear group
observer, is polynomial (Corollary~\ref{cor:solvable}). So is every
observer whose translations are injective, for instance every quasigroup,
and every observer built from such layers (Theorem~\ref{thm:cancellative},
Corollary~\ref{cor:mixed}). For three elements
with one binary operation the two sides meet: polynomial, solvable and free
of conjunctive contexts are the same (Theorem~\ref{prop:three}). They also
meet for semigroup observers of every size: polynomial iff free of
conjunctive contexts iff the semigroup is a local group, that is, all its
idempotents lie in the minimal ideal (Theorem~\ref{thm:semigroups}).
\end{enumerate}
Table~\ref{tab:summary} summarizes the results. We do not claim any result
for nonlinear tree grammars, for general $\Sigma$-grammars, or for
compressed inputs.

\begin{table}[t]
\centering\small
\begin{tabular}{>{\raggedright\arraybackslash}p{0.25\textwidth}>{\raggedright\arraybackslash}p{0.33\textwidth}>{\raggedright\arraybackslash}p{0.33\textwidth}}
\hline
Observer & Typed representatives $\tau$ & Characteristic data $\nrm K$\\
\hline
any finite algebra &
$\le\sum_{i<\mu}r^i$ (Remark~\ref{rem:A}); polynomial under the criteria
of Section~\ref{subsec:criteria} &
$\le(N+P')N(1+r\tau)$ (Theorem~\ref{thm:charsample})\\
injective translations (e.g.\ quasigroups) &
$\kappa_D\le1+r^{q-2}$, polynomial (Theorem~\ref{thm:cancellative}) &
polynomial (Theorem~\ref{thm:charsample})\\
sequentially solvable (e.g.\ solvable) &
$O((rmqs)^\ell(\theta+1))$ (Corollary~\ref{cor:solvable}) &
polynomial (Theorem~\ref{thm:charsample})\\
linear group observer (e.g.\ affine) &
$\le\theta+(\kappa-1)\mu(1+(r-1)\theta)$ (Theorem~\ref{thm:A}); $\mu$ is
needed (Proposition~\ref{prop:tight}) &
$O(\nrm G^3(\theta+1))$ (Corollary~\ref{cor:linear})\\
any algebra with a (relative, rooted) conjunctive context (Definition~\ref{def:conj}) &
$\ge2^n$ for compact thin presentations (Theorem~\ref{thm:conj}) &
$\ge2^n$ for every learner (Theorem~\ref{thm:conj})\\
two elements, all operations affine &
polynomial (Theorem~\ref{thm:D}) &
polynomial (Corollary~\ref{cor:linear}, Theorem~\ref{thm:general})\\
two elements, some operation not affine &
exponential family (Theorem~\ref{thm:D}) &
exponential for every learner, every signature
(Theorem~\ref{thm:general}; explicit families in
Theorems~\ref{thm:C}, \ref{thm:C2}, \ref{thm:dichotomy})\\
semigroup $S$ with all constants &
polynomial iff $S$ is a local group, else exponential family
(Theorem~\ref{thm:semigroups}) &
polynomial for $\B_h$ iff $S$ is a local group, else exponential for every learner (Theorem~\ref{thm:semigroups})\\
\hline
\end{tabular}
\caption{Summary. Sizes are expanded node counts; $\theta$ and $\nrm G$ are
those of an arbitrary presentation of the target; signature and observer are
fixed.}\label{tab:summary}
\end{table}

\section{Preliminaries}\label{sec:prelim}

\paragraph{Trees and contexts.}
$\Sigma$ is a finite ranked alphabet, $\Sigma_k$ its symbols of arity $k$,
and $\T$ the set of ground terms (trees). $\size t$ is the number of nodes
of $t$. The depth of a node is the number of edges from the root. A
\emph{context} is a term over $\Sigma\cup\{\hole\}$ with exactly one
occurrence of the nullary symbol $\hole$; the identity context $\hole$ is
allowed. $c[t]$ is the result of replacing $\hole$ by $t$, and $\size c$
counts the nodes of $c$ other than $\hole$, so $\size{c[t]}=\size c+\size t$.
An \emph{$s$-context} has $s$ distinct holes $\hole_1,\dots,\hole_s$, each
occurring exactly once. Under a prefix encoding with one token per symbol the
token length of a tree equals its node count.

\paragraph{Finite observers.}
A finite $\Sigma$-algebra $\A$ has a finite carrier $A$, $q:=\size A$, and
operations $f^{\A}:A^k\to A$ for $f\in\Sigma_k$. The unique homomorphism
$h:\T\to\A$ is the \emph{observer}. Each context $c$ induces a map
$h_c:A\to A$ with $h(c[t])=h_c(h(t))$ (induction on $c$); in particular
$h(t)=h(u)$ implies $h(c[t])=h(c[u])$. The observer is fixed and known to
the learner.

\paragraph{Regular tree grammars.}
An RTG $G=(N,\Sigma,R,S_0)$ has rules $A\to f(A_1,\dots,A_k)$ with
$f\in\Sigma_k$ ($k=0$ allowed) and one start symbol; there are no unit rules.
$L_G(A)$ is the set of trees derivable from $A$ (the $k$ children of a rule
are derived independently) and $L(G)=L_G(S_0)$. A nonterminal is
\emph{productive} if $L_G(A)\ne\emptyset$; $G$ is \emph{reduced} if every
nonterminal is productive and reachable from $S_0$. We write $m=\size N$,
$P=\size R$, $r$ for the maximal arity of a rule, and
$\nrm G=\sum_{\rho\in R}(1+\mathrm{arity}(\rho))$. When all nonterminals are
productive,
\[
\theta(G)=\max_{A\in N}\min_{t\in L_G(A)}\size t,
\qquad
\tau(G,h)=\max_{(A,p)\ \text{realized}}\ \min_{t\in L_G(A),\,h(t)=p}\size t,
\]
where $(A,p)$ is \emph{realized} if $h(t)=p$ for some $t\in L_G(A)$. Let
$\mu(G,h)\le mq$ be the number of realized pairs. Clearly $\theta\le\tau$.

\paragraph{Typed substitutability.}
For $L\subseteq\T$ and $t\in\T$ let $\D_L(t)=\{c:c[t]\in L\}$.

\begin{definition}
$L$ is \emph{$h$-substitutable} if for all $t,u\in\T$,
$h(t)=h(u)$ and $\D_L(t)\cap\D_L(u)\ne\emptyset$ imply $\D_L(t)=\D_L(u)$.
$\C_h$ is the class of such languages and $\C_h^{\mathrm{reg}}$ its regular
members.
\end{definition}

The condition quantifies over all ground trees, not over nonterminals of a
particular grammar; since $\D_L(t)\ne\emptyset$ exactly when $t$ is a
subtree of a tree of $L$, it suffices to quantify over such subtrees. With a
one-element observer this is the substitutability of
\cite{ClarkEyraud2007,Yoshinaka2015} for trees.

\begin{lemma}\label{lem:congruence}
If $\D_L(s_j)=\D_L(t_j)$ for $1\le j\le k$, then
$\D_L(f(s_1,\dots,s_k))=\D_L(f(t_1,\dots,t_k))$.
\end{lemma}
\begin{proof}
Replace one argument at a time. For every context $c$ and every $j$,
\[
c[f(t_1,\dots,t_{j-1},s_j,s_{j+1},\dots,s_k)]\in L
\iff
c[f(t_1,\dots,t_{j-1},t_j,s_{j+1},\dots,s_k)]\in L,
\]
by applying $\D_L(s_j)=\D_L(t_j)$ to the context
$c[f(t_1,\dots,t_{j-1},\hole,s_{j+1},\dots,s_k)]$.
\end{proof}

\paragraph{Learning model.}
A \emph{set-driven operator} $\B$ maps each finite $S\subseteq\T$ to an RTG
$\B(S)$ (possibly with several start symbols, which can be merged by a fresh
start symbol at most doubling the size). A finite $K\subseteq L$ is a
\emph{characteristic sample} for $\B$ and $L$ if $L(\B(S))=L$ for every
finite $S$ with $K\subseteq S\subseteq L$; this is the definition of the
companion papers. Its \emph{total size} is $\nrm K=\sum_{t\in K}\size t$,
which we distinguish from the cardinality $\#K$. Texts, TxtEx-identification
and locking sequences are as in \cite{Gold1967,BlumBlum1975}: a
\emph{locking sequence} of a learner $M$ for $L$ is a finite sequence
$\sigma$ of elements of $L$ such that $M(\sigma)$ is a grammar for $L$ and
$M(\sigma\gamma)=M(\sigma)$ for every finite sequence $\gamma$ of elements
of $L$. No membership queries, negative data or parse information are
given.

\section{Typed representatives}\label{sec:rep}

\subsection{An elementary separation}

\begin{proposition}\label{prop:andxor}
Let $\Sigma=\{a,b,f\}$ with $a,b$ nullary and $f$ binary, and
$G_n$: $A_0\to a\mid b$, $A_i\to a\mid f(A_{i-1},A_{i-1})$ $(1\le i\le n)$.
Then $\theta(G_n)=1$, and for the observers on $\{0,1\}$ with $a\mapsto0$,
$b\mapsto1$: $\tau(G_n,h)=2^{n+1}-1$ if $f^{\A}=\land$, and
$\tau(G_n,h)=2n+1$ if $f^{\A}=\oplus$.
\end{proposition}
\begin{proof}
Each $A_i$ derives $a$. For $\land$, a tree of type $1$ from $A_i$ $(i\ge1)$
cannot be $a$, so it is $f(t_1,t_2)$ with both $t_j$ of type $1$ from
$A_{i-1}$; by induction the only one is the complete binary tree of height
$i$ with leaves $b$, of size $2^{i+1}-1$. For $\oplus$, a type-$1$ tree
$f(t_1,t_2)$ needs exactly one child of type $1$; the other can be $a$, so the
least sizes satisfy $s_0=1$, $s_i=s_{i-1}+2$. Type $0$ is always realized by
$a$. Take the maximum over realized pairs.
\end{proof}

The languages $L(G_n)$, $n\ge1$, are not $h$-substitutable for either
observer: $a$ and $f(a,a)$ both have value $0$ and share the context $\hole$,
but the context $c_n=f(\cdots f(f(\hole,b),a)\cdots,a)$ with $n$ nested
$f$'s lies in $\D_{L(G_n)}(a)$ and not in $\D_{L(G_n)}(f(a,a))$, since its
leaf $b$ forces the hole to the level of $A_0$. The lower bound of
Section~\ref{sec:lower} therefore uses a different family.

\subsection{Linear group observers}

\begin{definition}\label{def:linear}
Let $\mathbb G$ be a finite group with identity $1$. A map $f:\mathbb G^k\to \mathbb G$ is a
\emph{linear word operation} if
\[
f(p_1,\dots,p_k)=a_0\,\psi_1(p_{\pi(1)})\,a_1\,\psi_2(p_{\pi(2)})\cdots
\psi_k(p_{\pi(k)})\,a_k
\]
for a permutation $\pi$ of $\{1,\dots,k\}$, elements $a_0,\dots,a_k\in \mathbb G$,
and maps $\psi_j$ each of which is an endomorphism or an anti-endomorphism
($\psi(xy)=\psi(y)\psi(x)$) of $\mathbb G$. A finite $\Sigma$-algebra on $\mathbb G$ whose
operations are all linear word operations is a \emph{linear group observer}.
Set $\kappa=\mathsf D(\mathbb G)$, the Davenport constant
\cite{GeroldingerHalterKoch2006}, if $\mathbb G$ is abelian, and $\kappa=\size{\mathbb G}$
otherwise.
\end{definition}

Over an abelian group (written additively) the linear word operations are
exactly the affine maps $b+\sum_j\varphi_j(p_j)$ with
$\varphi_j\in\mathrm{End}(\mathbb G)$, including constant and projection maps.
Always $\kappa\le q$.

\begin{lemma}\label{lem:word}
For every $s$-context $C$ over a linear group observer there exist a
permutation $\sigma$ of $\{1,\dots,s\}$, elements $g_0,\dots,g_s$, and
maps $\Psi_1,\dots,\Psi_s$, each of them an endomorphism or an
anti-endomorphism, such that
\[
h(C[t_1,\dots,t_s])=g_0\,\Psi_1(h(t_{\sigma(1)}))\,g_1\cdots
\Psi_s(h(t_{\sigma(s)}))\,g_s\quad\text{for all } t_1,\dots,t_s\in\T .
\]
\end{lemma}
\begin{proof}
Induction on $C$. For $C=\hole_1$ take $g_0=g_1=1$ and $\Psi_1=\mathrm{id}$.
Let $C=f(C_1,\dots,C_k)$; a $C_j$ without holes is a ground tree, whose value
is a constant. Substitute the expressions for the $C_j$ into the expression
for $f^{\A}$. An endomorphism maps an expression of the displayed form to
one of the same form with the same order of holes; an anti-endomorphism to
one with the reversed order. Compositions of endomorphisms and
anti-endomorphisms are again of one of the two kinds. Every hole occurs in
exactly one $C_j$ and every argument of $f^{\A}$ occurs once, so each hole
occurs exactly once in the result.
\end{proof}

\begin{lemma}\label{lem:conj}
Let $F(x_1,\dots,x_s)=g_0\Psi_1(x_{\sigma(1)})g_1\cdots\Psi_s(x_{\sigma(s)})g_s$
as in Lemma~\ref{lem:word}, and fix $v_i,v'_i\in \mathbb G$. For
$U\subseteq\{1,\dots,s\}$ let $F_U$ be the value with $x_i=v'_i$ for
$i\in U$ and $x_i=v_i$ otherwise. Put
$P_j=g_0\Psi_1(v_{\sigma(1)})g_1\cdots\Psi_j(v_{\sigma(j)})$,
$\delta_j=\Psi_j(v_{\sigma(j)})^{-1}\Psi_j(v'_{\sigma(j)})$ and
$\varepsilon_j=P_j\delta_jP_j^{-1}$. Then
\[
F_U=\Bigl(\prod_{1\le j\le s,\ \sigma(j)\in U}\varepsilon_j\Bigr)\,F_\emptyset,
\]
the product taken in increasing order of $j$.
\end{lemma}
\begin{proof}
Let $y_j=\Psi_j(v_{\sigma(j)})\delta_j$ if $\sigma(j)\in U$ and
$y_j=\Psi_j(v_{\sigma(j)})$ otherwise, so $F_U=g_0y_1g_1\cdots y_sg_s$. We
show by induction on $j$ that
$g_0y_1g_1\cdots y_j=E_jP_j$ with
$E_j=\prod_{i\le j,\ \sigma(i)\in U}\varepsilon_i$ (with $P_0=g_0$). The case
$j=0$ is trivial. For the step, multiply on the right by
$g_jy_{j+1}$. If $\sigma(j+1)\notin U$ this gives $E_jP_{j+1}$. Otherwise it
gives $E_jP_{j+1}\delta_{j+1}=E_j(P_{j+1}\delta_{j+1}P_{j+1}^{-1})P_{j+1}=
E_{j+1}P_{j+1}$. Finally multiply by $g_s$; with $U=\emptyset$ this gives
$F_\emptyset=P_sg_s$.
\end{proof}

\begin{lemma}\label{lem:zero}
Every sequence $\varepsilon_1,\dots,\varepsilon_\ell$ in a finite group $\mathbb G$
with $\ell\ge\size{\mathbb G}$ has a block with $\varepsilon_a\cdots\varepsilon_b=1$
for some $1\le a\le b\le\ell$. If $\mathbb G$ is abelian and $\ell\ge\mathsf D(\mathbb G)$,
it has a nonempty subsequence with sum $0$.
\end{lemma}
\begin{proof}
The $\ell+1>\size{\mathbb G}$ prefix products $\varepsilon_1\cdots\varepsilon_i$
$(0\le i\le\ell)$ contain two equal ones, $i<i'$; then
$\varepsilon_{i+1}\cdots\varepsilon_{i'}=1$. The abelian statement is the
definition of $\mathsf D(\mathbb G)$.
\end{proof}

\begin{theorem}\label{thm:A}
Let $h$ be a linear group observer and $G$ an RTG whose nonterminals are all
productive, with $\theta=\theta(G)$, $\mu=\mu(G,h)$ and maximal arity $r$.
Then
\[
\tau(G,h)\le\theta+(\kappa-1)\,\mu\,\bigl(1+(r-1)\theta\bigr)
\le\theta+(q-1)\,mq\,(1+r\theta).
\]
\end{theorem}
\begin{proof}
Fix a realized pair $(A,p)$, a tree $t\in L_G(A)$ with $h(t)=p$ of minimum
size, and one derivation of $t$ from $A$. For a node $v$ let $t_v$ be its
subtree and $N(v)$ its nonterminal; $(N(v),h(t_v))$ is realized.

\emph{Paths.} Let $u$ be a proper ancestor of $v$ with
$(N(u),h(t_u))=(N(v),h(t_v))$. Replacing $t_u$ by $t_v$ (and the derivation
below $u$ by that of $t_v$) yields a tree of $L_G(A)$ whose value is
$h_c(h(t_v))=h_c(h(t_u))=p$ for the context $c$ of $u$, and which is
strictly smaller. Hence every root-to-leaf path has at most $\mu$ nodes.

\emph{Big nodes.} Call $v$ big if $\size{t_v}>\theta$, and let $B$ be the set
of big nodes. Ancestors of big nodes are big.

\emph{Antichains.} Let $U$ be a set of pairwise incomparable big nodes and
suppose $\size U\ge\kappa$. For $v\in U$ choose $w_v\in L_G(N(v))$ with
$\size{w_v}\le\theta<\size{t_v}$. Let $C$ be the $\size U$-context obtained
by cutting out the subtrees at $U$. By Lemma~\ref{lem:word}, $h$ of
$C[\dots]$ has the form of Lemma~\ref{lem:conj} with base values $h(t_v)$
and new values $h(w_v)$. By Lemma~\ref{lem:zero} there is a nonempty
$U'\subseteq U$ — a block of consecutive positions of the expression in
general, an arbitrary zero-sum subsequence in the abelian case — whose
product of the $\varepsilon_j$ is $1$; by Lemma~\ref{lem:conj} replacing
$t_v$ by $w_v$ for exactly the $v\in U'$ keeps the value $p$. The result
lies in $L_G(A)$, because each replaced subtree is derived from $N(v)$,
and it is strictly smaller than $t$, a contradiction. Thus every antichain of
big nodes has fewer than $\kappa$ elements.

\emph{Counting.} If $B=\emptyset$ then $\size t\le\theta$. Otherwise $B$ is a
rooted subtree containing the root; its leaves form an antichain, so there
are at most $\kappa-1$ of them, and every node of $B$ lies on a path from the
root to a leaf of $B$, which has at most $\mu$ nodes. Hence
$\size B\le(\kappa-1)\mu$. The children of nodes of $B$ that are not in $B$
number $\sum_{v\in B}\mathrm{arity}(v)-(\size B-1)\le(r-1)\size B+1$, and
each roots a subtree of size at most $\theta$. Therefore
$\size t\le\size B+((r-1)\size B+1)\theta=\theta+\size B(1+(r-1)\theta)$.
\end{proof}

\begin{remark}\label{rem:A}
The draft version of this bound for $f^{\A}(p_1,\dots,p_k)=b_f+\sum_jp_j$
used canonical derivations with a lexicographic tie-break. That argument is
correct, but the tie-break is unnecessary: the threshold $\size{t_v}>\theta$
makes every replacement strictly decreasing. The coefficients $\psi_j$ may
be non-injective, and the operations need not preserve the order of
arguments. Without any assumption on $\A$, the path bound alone gives
$\tau\le\sum_{i<\mu}r^i$; this is a standard pumping estimate.
\end{remark}

The linear dependence on $\mu$ cannot be removed, even for a cyclic group
and unary operations.

\begin{proposition}\label{prop:tight}
Let $q\ge2$ and $m\ge1$ with $\gcd(m,q)=1$, $\Sigma=\{a,g\}$ with $a$
nullary and $g$ unary, and let $h$ map into $\mathbb Z_q$ with $a\mapsto0$
and $g^{\A}(p)=p+1$. Let $G$ have nonterminals $A_0,\dots,A_{m-1}$ and rules
$A_0\to a$ and $A_i\to g(A_{(i+1)\bmod m})$ $(0\le i<m)$. Then
$\theta(G)=m$ and $\mu(G,h)=\tau(G,h)=mq$.
\end{proposition}
\begin{proof}
$L_G(A_i)=\{g^k(a):k\ge0,\ k\equiv-i\pmod m\}$ and $h(g^k(a))=k\bmod q$.
The least such $k$ is largest for $i=1$, where it is $m-1$, so $\theta=m$.
By the Chinese remainder theorem, for every $(i,p)$ the conditions
$k\equiv-i\pmod m$ and $k\equiv p\pmod q$ define one residue class modulo
$mq$; hence all $mq$ pairs are realized, the least tree of type $p$ from
$A_i$ has size $k_0+1$ for the least representative $k_0\in[0,mq-1]$, and
$k_0=mq-1$ occurs (for $i=1$ and $p=q-1$).
\end{proof}

Here Theorem~\ref{thm:A} gives $\tau\le m+(q-1)mq$, since $r=1$ and
$\mathsf D(\mathbb Z_q)=q$; the true value $mq$ shows that the bound is
off by at most a factor $q-1$ for this family.

\subsection{Two general criteria for polynomial representatives}
\label{subsec:criteria}

The proof of Theorem~\ref{thm:A} uses the group structure only through the
cancellation of changes on large antichains. We isolate this property, and a
second, cost-based one. Let $D=\{h(t):\size t\ge2\}$ be the set of values of
trees that are not leaves.

\begin{definition}\label{def:kappaD}
A \emph{switch configuration} consists of an $s$-context $C$ ($s\ge1$) and
pairs $(p_i,p'_i)\in D^2$ for $1\le i\le s$. For $U\subseteq\{1,\dots,s\}$
let $C_U$ be the value of $C$ when hole $i$ is filled with a tree of value
$p'_i$ for $i\in U$ and of value $p_i$ otherwise. The configuration is
\emph{fully sensitive} if $C_U\ne C_\emptyset$ for every nonempty $U$. The
\emph{cancellation number} $\kappa_D(h)\in\mathbb N\cup\{\infty\}$ is $1$
plus the supremum of the numbers of holes of fully sensitive
configurations (and $1$ if there are none).
\end{definition}

\begin{theorem}[Cancellation criterion]\label{thm:cancel}
If $\kappa_D(h)<\infty$, then for every RTG $G$ whose nonterminals are all
productive, with $T=1+r\theta(G)$,
\[
\tau(G,h)\le T+(\kappa_D(h)-1)\,\mu\,\bigl(1+(r-1)T\bigr).
\]
\end{theorem}
\begin{proof}
Follow the proof of Theorem~\ref{thm:A} with threshold $T$ in place of
$\theta$: call $v$ big if $\size{t_v}>T$. The path bound and the counting
are unchanged. For an antichain $U$ of big nodes with
$\size U\ge\kappa_D$, let $N(v)\to g(Y_1,\dots,Y_k)$ be the rule used at
$v$ and $w_v=g(w_1,\dots,w_k)$ with $w_j$ a least tree of $L_G(Y_j)$; then
$w_v\in L_G(N(v))$ and $\size{w_v}\le1+r\theta=T<\size{t_v}$. Both $t_v$ and
$w_v$ are not leaves, so their values lie in $D$. If $h(w_v)=h(t_v)$ for
some $v$, replacing $t_v$ by $w_v$ alone gives a smaller tree of the same
value. Otherwise the context with holes at $U$, with $p_v=h(t_v)$ and
$p'_v=h(w_v)$, is a switch configuration with $\size U\ge\kappa_D$ holes, so
it is not fully sensitive, and some nonempty set of replacements keeps the
root value. Either way $t$ was not minimal.
\end{proof}

For a linear group observer, Lemmas~\ref{lem:word}--\ref{lem:zero} show
$\kappa_D\le\kappa$, so Theorem~\ref{thm:cancel} contains
Theorem~\ref{thm:A} up to the threshold. Cancellation is not necessary for
polynomial representatives: an operation may let one child carry a costly
value while the others are cheap.

\begin{proposition}[Cost rankings]\label{prop:ranking}
Let $\rho:B\to\{0,\dots,K\}$ satisfy: for every $g\in\Sigma_k$ with $k\ge1$
and every $\vec q\in B^k$ with $p=g^{\A}(\vec q)$ there is a set
$J\subseteq\{1,\dots,k\}$ of jointly free positions ($g^{\A}(\vec q\,')=p$
for every $\vec q\,'$ that agrees with $\vec q$ outside $J$) such that
$\rho(q_j)<\rho(p)$ for all $j\notin J$ except at most one, for which
$\rho(q_j)=\rho(p)$. Then $\tau(G,h)\le M_K$ for every RTG $G$ with all
nonterminals productive, where $M_{-1}=0$ and
$M_k=\mu(1+r\max(\theta,M_{k-1}))$.
\end{proposition}
\begin{proof}
We show $d(A,p)\le M_{\rho(p)}$ for every realized pair, where $d(A,p)$ is
the least size of a tree of $L_G(A)$ of value $p$, by induction on
$k=\rho(p)$. Let $t$ be such a least tree, with root rule
$A\to g(Y_1,\dots,Y_k)$ and child values $\vec q$, and take $J$ as in the
hypothesis. Replace the children at positions in $J$ by least trees of their
nonterminals, those at positions $j\notin J$ with $\rho(q_j)<k$ by least
trees of value $q_j$, and keep the exceptional child $j^*$ (if any). The
result has value $p$, so $d(A,p)\le1+(r-1)\max(\theta,M_{k-1})+
d(Y_{j^*},q_{j^*})$, and $d(Y_{j^*},q_{j^*})<d(A,p)$ because the original
child is a tree of that pair. Iterating gives a chain of pairs of rank $k$
with strictly decreasing $d$, hence of length at most $\mu$.
\end{proof}

The two criteria combine. Call $\rho:B\to\{0,\dots,K\}$ \emph{admissible} if
for every $g\in\Sigma_k$ ($k\ge1$) and $\vec q\in B^k$ with $p=g^{\A}(\vec q)$
there is a jointly free set $J$ (as in Proposition~\ref{prop:ranking}) with
$\rho(q_j)\le\rho(p)$ for all $j\notin J$; call such $J$ \emph{valid} for
$\vec q$. For a rank $k$ let $\kappa_k$ be $1$ plus the supremum of the
numbers of holes of fully sensitive switch configurations in which every
hole and every node containing a hole has a base value of rank $k$, and in
which at every node the positions of the hole-containing children avoid
some $J$ valid for the base values of the children.

\begin{proposition}[Layered cancellation]\label{prop:layered}
If $\rho$ is admissible and $\kappa_k<\infty$ for every $k$, then
$\tau(G,h)\le M_K$ for every RTG $G$ with all nonterminals productive, where
$M_{-1}=0$, $T_k=1+r\max(\theta,M_{k-1})$ and
$M_k=T_k+(\kappa_k-1)\mu(1+(r-1)T_k)$.
\end{proposition}
\begin{proof}
Induction on $k=\rho(p)$; let $t$ be a least tree of $L_G(A)$ of value $p$
and fix, at every node of $t$, a set $J$ valid for its child values.
Replacing all children in $J$ by least trees of their nonterminals keeps the
value, so by minimality each of them already has size at most $\theta$; a
child outside $J$ of rank below $k$ is a least tree for its pair and has
size at most $M_{k-1}$. Hence every node of size greater than $T_k$ has
rank $k$, lies at a position outside the chosen $J$ of its parent, and has
only such nodes as ancestors. These big nodes are closed under ancestors,
and an antichain of $\kappa_k$ of them, together with the replacements
$w_v$ of the proof of Theorem~\ref{thm:cancel} (of size at most
$1+r\theta\le T_k$), is a configuration of the kind counted by $\kappa_k$.
The rest of the proof of Theorem~\ref{thm:cancel} applies with threshold
$T_k$.
\end{proof}

With a single rank this is Theorem~\ref{thm:cancel}; if every node has at
most one child of equal rank outside $J$, configurations have one hole and
$\kappa_k\le2$, which gives Proposition~\ref{prop:ranking} with a slightly
different bound. A further criterion passes to a quotient.

\begin{theorem}[Congruence criterion]\label{thm:congruence}
Let $\vartheta$ be an equivalence on $B$ compatible with all operations of
$\A$, let $h_\vartheta$ be the composition of $h$ with the quotient map, and
suppose that $\tau(G,h_\vartheta)\le T_\vartheta(G)$ for all RTGs $G$.
Let $\kappa_\vartheta$ be $1$ plus the supremum of the numbers of holes of
fully sensitive switch configurations with bases $p_i\in D$ and alternatives
$p'_i\in B$ such that $p'_i\mathrel{\vartheta}p_i$. If
$\kappa_\vartheta<\infty$, then with $T=T_\vartheta(G)$,
\[
\tau(G,h)\le T+(\kappa_\vartheta-1)\,\mu\,\bigl(1+(r-1)T\bigr).
\]
\end{theorem}
\begin{proof}
As in Theorem~\ref{thm:cancel}, with threshold $T$ and the following
replacements. For a big node $v$, the pair
$(N(v),[h(t_v)]_\vartheta)$ is realized for $h_\vartheta$, so some
$w_v\in L_G(N(v))$ with $h(w_v)\mathrel{\vartheta}h(t_v)$ has size at most
$T<\size{t_v}$. If $h(w_v)=h(t_v)$ for some $v$, replace it alone; otherwise
an antichain of $\kappa_\vartheta$ big nodes gives a configuration of the
kind counted by $\kappa_\vartheta$, which is not fully sensitive.
\end{proof}

The quotient bound $T_\vartheta$ may itself come from any of the criteria,
so the theorem can be iterated along a chain of congruences, in the spirit
of nilpotent algebras. The pair abstraction of
Proposition~\ref{prop:decide}(2) computes $\kappa_k$ and $\kappa_\vartheta$ as
well, with the obvious restrictions on leaves and on nodes.

A structural sufficient condition for a finite $\kappa_\vartheta$ comes from
commutator theory. A \emph{linear polynomial} of $\A$ is a map $B^s\to B$
given by a term over $\Sigma$, the elements of $B$ (as constants) and
variables $x_1,\dots,x_s$, each variable occurring exactly once; every
$s$-context induces one. A congruence $\vartheta$ of $\A$ is \emph{abelian}
if for every linear polynomial $\pi(\vec x,\vec y)$ and all tuples
$\vec a\mathrel\vartheta\vec b$, $\vec c\mathrel\vartheta\vec d$
(componentwise)
\[
\pi(\vec a,\vec c)=\pi(\vec a,\vec d)\ \Longrightarrow\
\pi(\vec b,\vec c)=\pi(\vec b,\vec d).
\]
This is the term condition $C(\vartheta,\vartheta;0)$ of commutator theory
\cite{FreeseMcKenzie1987,HobbyMcKenzie1988}, restricted to linear
polynomials; congruences that are abelian in the usual sense are abelian
here. Groups need a weaker, ordered form. We call $\vartheta$
\emph{sequentially abelian} if for every linear polynomial
$\pi(x_1,\dots,x_n)$ and all $\vartheta$-classes $K_1,\dots,K_n$ the
variables can be listed in an order, say $x_1,\dots,x_n$, such that for all
$a\le b\le n$, all $\vec a,\vec b\in K_1\times\dots\times K_a$, all
$\vec c,\vec d\in K_{a+1}\times\dots\times K_b$ and all
$\vec e\in K_{b+1}\times\dots\times K_n$
\[
\pi(\vec a,\vec c,\vec e)=\pi(\vec a,\vec d,\vec e)\ \Longrightarrow\
\pi(\vec b,\vec c,\vec e)=\pi(\vec b,\vec d,\vec e).
\]
Abelian congruences are sequentially abelian (any order works; fix
$\vec e$ as parameters). We call $\A$ \emph{sequentially solvable} if there
is a chain $0_B=\vartheta_0\subseteq\vartheta_1\subseteq\dots\subseteq
\vartheta_\ell=1_B$ of congruences such that $\vartheta_{i+1}/\vartheta_i$
is a sequentially abelian congruence of $\A/\vartheta_i$ for every $i<\ell$.
If the factors are abelian for all polynomials, not only linear ones, the
chain shows that $\A$ is solvable in the sense of commutator theory (the
term condition modulo $\vartheta_i$ is the term condition in
$\A/\vartheta_i$, and $[\vartheta_{i+1},\vartheta_{i+1}]\le\vartheta_i$
bounds the derived series); conversely the derived series of a solvable
algebra is such a chain. So solvable algebras are sequentially solvable.

\begin{theorem}[Abelian and group layers]\label{thm:abelian}
Let $\vartheta$ be a sequentially abelian congruence of $\A$ whose classes
have at most $s$ elements. Then $\kappa_\vartheta\le s$. Hence, if the
quotient observer $h_\vartheta$ has property $\mathrm P$ (defined below), so
has $h$, with the bound of Theorem~\ref{thm:congruence} for
$\kappa_\vartheta=s$.
\end{theorem}
\begin{proof}
Let $C$ be a fully sensitive switch configuration with $n$ holes, bases
$p_i$ and alternatives $p'_i\mathrel\vartheta p_i$, let $\pi$ be the linear
polynomial of $C$ and $K_i$ the class of $p_i$, and number the holes in an
order given by the definition. Let $v_j=C_{\{1,\dots,j\}}$ for
$0\le j\le n$. Since $\vartheta$ is compatible with the operations, all
$v_j$ lie in the $\vartheta$-class of $v_0$. If $n\ge s$, then $v_a=v_b$
for some $a<b$. With $\vec a=(p'_1,\dots,p'_a)$, $\vec b=(p_1,\dots,p_a)$,
$\vec c=(p_{a+1},\dots,p_b)$, $\vec d=(p'_{a+1},\dots,p'_b)$ and
$\vec e=(p_{b+1},\dots,p_n)$ we have
$\pi(\vec a,\vec c,\vec e)=v_a=v_b=\pi(\vec a,\vec d,\vec e)$, so
$\pi(\vec b,\vec c,\vec e)=\pi(\vec b,\vec d,\vec e)$, that is,
$C_\emptyset=C_{\{a+1,\dots,b\}}$, contradicting full sensitivity. So
$n\le s-1$ and $\kappa_\vartheta\le s$. The second statement is
Theorem~\ref{thm:congruence}.
\end{proof}

\begin{corollary}\label{cor:solvable}
Every sequentially solvable finite observer, in particular every solvable
one, has property $\mathrm P$. With a chain of length $\ell$ whose factors
have classes of size at most $s$, $\tau(G,h)\le T_0$, where
$T_\ell=\theta(G)$ and $T_i=T_{i+1}+(s-1)\,mq\,(1+(r-1)T_{i+1})$; thus
$\tau(G,h)=O\bigl((rmq\,s)^{\ell}(\theta(G)+1)\bigr)$ for fixed $\A$.
\end{corollary}
\begin{proof}
Induction from $i=\ell$ down to $0$, applying Theorem~\ref{thm:abelian} to
the congruence $\vartheta_{i+1}/\vartheta_i$ of $\A/\vartheta_i$, whose
quotient is $\A/\vartheta_{i+1}$; the observer into the one-element algebra
$\A/\vartheta_\ell$ has $\tau=\theta$, and the number of realized pairs is
at most $mq$ at every level.
\end{proof}

The layers can be of two different kinds. Affine observers over abelian
groups are abelian ($1_B$ is abelian), so Corollary~\ref{cor:solvable}
gives Theorem~\ref{thm:A} in the abelian case again, with a polynomial bound
of a different shape and $\kappa=q$ in place of the Davenport constant, and
it gives the polynomial half of Theorem~\ref{thm:D} below. For linear group
observers $1_B$ is sequentially abelian but in general not abelian. More
generally, call $\A$ a \emph{group-word extension} of an algebra $\mathcal Q$
on $Q$ by a finite group $\mathbb G$ if $B=Q\times\mathbb G$ and every
operation has the form
\[
g\bigl((a_1,x_1),\dots,(a_k,x_k)\bigr)=\bigl(g^{\mathcal Q}(\vec a),\,
W_{g,\vec a}(x_1,\dots,x_k)\bigr),
\]
where each $W_{g,\vec a}$ is a linear word operation on $\mathbb G$
(Definition~\ref{def:linear}) whose constants, order of arguments and
(anti-)endomorphisms may depend on $\vec a$. Split extensions by an abelian
group, with $W_{g,\vec a}(\vec x)=\sum_jM_{g,j}(\vec a)x_j+c_g(\vec a)$, are
the abelian special case.

\begin{lemma}\label{lem:groupword}
In a group-word extension the kernel $\vartheta$ of the projection to $Q$ is
sequentially abelian. In particular $1_B$ is sequentially abelian for every
linear group observer.
\end{lemma}
\begin{proof}
Fix a linear polynomial $\pi(x_1,\dots,x_n)$ and classes
$K_i=\{a_i\}\times\mathbb G$. On $K_1\times\dots\times K_n$ the first
component of $\pi$ is constant, and at every node of the term the first
components of the arguments are fixed. Hence, by the induction of
Lemma~\ref{lem:word} applied node by node with the word operations
$W_{g,\vec a}$ for these fixed $\vec a$, the second component equals
$g_0\Psi_1(x_{\sigma(1)})g_1\cdots\Psi_n(x_{\sigma(n)})g_n$ (writing $x_i$
also for the $\mathbb G$-component of the $i$-th argument). List the
variables in the order $\sigma$. For $a\le b$ the value then factors as
$L(\vec x)\,M(\vec y)\,R(\vec z)$, with $\vec x$ the first $a$ variables,
$\vec y$ the next $b-a$ and $\vec z$ the rest, and with $L,M,R$ products of
constants and of the $\Psi_j$-images of these variables only. If
$L(\vec a)M(\vec c)R(\vec e)=L(\vec a)M(\vec d)R(\vec e)$, cancellation in
$\mathbb G$ gives $M(\vec c)=M(\vec d)$, so the equality holds with any
$\vec b$ in place of $\vec a$. A linear group observer is the case of a
one-element $Q$.
\end{proof}

So Corollary~\ref{cor:solvable} applies to iterated extensions in which
abelian layers and group-word layers alternate in any order, for instance
to extensions of an affine observer on $\mathbb Z_2$ by the alternating
group $A_5$ whose word operations depend on the quotient values; no global
group structure on $B$ and no solvability is needed (already the direct
product, with $W(x,y)=xy$, has the multiplication of $A_5$ as a quotient
and so is not solvable). The
group $A_5$ itself shows that sequential solvability is strictly weaker than
solvability: with all constants its multiplication is a linear group
observer, but $A_5$ is simple, so its only congruences are $0_B$ and $1_B$,
and $1_B$ is not abelian, since the linear polynomial
$\pi(x,y_1,y_2)=y_1xy_2$ satisfies $\pi(1,1,1)=\pi(1,k,k^{-1})$ but
$\pi(g,1,1)\ne\pi(g,k,k^{-1})$ for non-commuting $g,k$.

A third kind of layer needs no term condition at all. A \emph{basic
translation} of $\A$ is a map $p\mapsto g^{\A}(c_1,\dots,c_{j-1},p,c_{j+1},
\dots,c_k)$ with $g\in\Sigma_k$ and $c_i\in B$. Call a congruence
$\vartheta$ \emph{cancellative} if every basic translation is injective on
every $\vartheta$-class. For instance $1_B$ is cancellative for every
quasigroup operation, more generally whenever every operation is
injective in each argument (as for $k$-ary quasigroups, and for linear
word operations with automorphisms $\psi_j$).

\begin{theorem}[Cancellative layers]\label{thm:cancellative}
Let $\vartheta$ be a cancellative congruence whose classes have at most
$s\ge2$ elements, and let $r\ge2$ bound the arities. Then
$\kappa_\vartheta\le1+r^{s-2}$. In particular, if every basic translation of
$\A$ is injective, then $\kappa_D\le1+r^{q-2}$ and $h$ has property
$\mathrm P$ by Theorem~\ref{thm:cancel}.
\end{theorem}
\begin{proof}
Let $C$ be a fully sensitive switch configuration with alternatives
$p'_i\mathrel\vartheta p_i$. For a node $v$ of $C$ above at least one hole
let $b_v$ be its value without switches and $X_v$ the set of its values
under all sets of switches of holes below $v$; then
$X_v\subseteq[b_v]_\vartheta$, so $\size{X_v}\le s$, and $\size{X_v}=2$ at a
hole. As noted in the proof of Proposition~\ref{prop:decide}(2), full
sensitivity at the root implies that no nonempty set of switches below $v$
gives the value $b_v$ at $v$. If exactly one child $w$ of $v$ lies above a
hole, $X_v$ is the image of $X_w$ under a basic translation, so
$\size{X_v}=\size{X_w}$ by cancellativity. Let $w_1,\dots,w_l$ ($l\ge2$) be
the children of $v$ above holes. Switches below different children are
independent, so $X_v=g^{\A}(X_{w_1},\dots,X_{w_l})$ with the other arguments
fixed. Suppose $\size{X_v}=\size{X_{w_1}}$ and fix $x_2\in X_{w_2}$ with
$x_2\ne b_{w_2}$ and $x_t=b_{w_t}$ for $t>2$. The map
$x\mapsto g^{\A}(x,x_2,\dots,x_l)$ is a basic translation, injective on the
class of $b_{w_1}$, so it maps $X_{w_1}$ onto $X_v\ni b_v$: some $x\in
X_{w_1}$ gives $b_v$ together with a nonempty set of switches below $w_2$, a
contradiction. Hence $\size{X_v}>\size{X_{w_t}}$ for every $t$. Along a
path from the root down to a hole, $\size{X_v}$ therefore never increases
downwards, decreases strictly below every node with at least two
hole-containing children, and ends at $2$; so such a path meets at most
$s-2$ of these nodes, each with at most $r$ hole-containing children, and
there are at most $r^{s-2}$ holes.
\end{proof}

\begin{corollary}\label{cor:mixed}
If $\A$ has a chain of congruences
$0_B=\vartheta_0\subseteq\dots\subseteq\vartheta_\ell=1_B$ in which every
factor $\vartheta_{i+1}/\vartheta_i$ is sequentially abelian or
cancellative in $\A/\vartheta_i$, then $h$ has property $\mathrm P$.
\end{corollary}
\begin{proof}
As for Corollary~\ref{cor:solvable}, using Theorem~\ref{thm:abelian} or
Theorem~\ref{thm:cancellative} at each level and
Theorem~\ref{thm:congruence}.
\end{proof}

Cancellative layers are not covered by solvability: of the $576$ quasigroup
operations on four elements, $384$ do not give a solvable algebra (with all
constants), but all of them have property $\mathrm P$ by
Theorem~\ref{thm:cancellative}. So already on four elements property
$\mathrm P$ is strictly weaker than solvability. They are not even
sequentially solvable, so the two kinds of layers in
Corollary~\ref{cor:mixed} are independent.

\begin{example}\label{ex:quasigroup}
Let $Q_4$ be the commutative quasigroup on $\{0,1,2,3\}$ with rows
$(0,1,3,2)$, $(1,2,0,3)$, $(3,0,2,1)$, $(2,3,1,0)$ (row $x$ lists
$x\cdot0,\dots,x\cdot3$). Its only congruences are $0_B$ and $1_B$ (direct
check of the $14$ nontrivial partitions). The linear polynomial
$\pi(x,y,z,w)=(x\cdot y)\cdot(z\cdot w)$ shows that $1_B$ is not
sequentially abelian: in any order of the variables take the split with
$\vec x$ the first variable and $\vec y$ the other three. For the variable
$x$, $\pi(0,0,0,0)=0=\pi(0,1,0,3)$ but $\pi(1,0,0,0)=1\ne2=\pi(1,1,0,3)$;
since $\pi$ is invariant under $x\leftrightarrow y$ and under
$(x,y)\leftrightarrow(z,w)$, the same holds for every first variable. Hence
$Q_4$ is not sequentially solvable, while $1_B$ is cancellative and $Q_4$
has property $\mathrm P$ with $\kappa_D\le5$. Conversely, the two-element
null semigroup ($pq=0$ for all $p,q$) is abelian but has no cancellative
layer, since its translations are constant.
\end{example}

\subsection{A dichotomy for two-element observers}

We say that $\A$ has property $\mathrm P$ if there is a polynomial $p_{\A}$
with $\tau(G,h)\le p_{\A}(\nrm G,\theta(G))$ for every RTG $G$ with all
nonterminals productive, and property $\mathrm E$ if there are RTGs $G_n$
with $\nrm{G_n}$ and $\theta(G_n)$ polynomial in $n$ and
$\tau(G_n,h)\ge2^{n}$. They are mutually exclusive.

\begin{theorem}\label{thm:D}
Let $\A$ be a two-element $\Sigma$-algebra with $h(\T)=A$. Identify $A$
with $\mathbb Z_2$.
\begin{enumerate}
\item If every operation of $\A$ is affine over $\mathbb Z_2$, then
$\tau(G,h)\le\theta+\mu(1+(r-1)\theta)$; in particular $\A$ has $\mathrm P$.
\item Otherwise there are RTGs $G_n$ with $O(n)$ nonterminals and
rules, with $\theta(G_n)=O(1)$ and $\tau(G_n,h)\ge2^n$, where the
constants depend only on $\A$; in particular $\A$ has $\mathrm E$.
\end{enumerate}
\end{theorem}
\begin{proof}
(1) is Theorem~\ref{thm:A} with $\mathsf D(\mathbb Z_2)=2$. (The notion of
affine map does not depend on which element is called $0$.)

(2) Since $h$ is onto, there are ground terms $\gamma_0,\gamma_1$ with
$h(\gamma_c)=c$. A Boolean function is affine iff all its second
differences $\Delta_i\Delta_jf$ vanish; if $f^{\A}$ is not affine, choose a
point and indices $i\ne j$ where $\Delta_i\Delta_jf^{\A}\ne0$ and fix the
other arguments to that point using the $\gamma_c$. The resulting binary
function is not affine. The eight non-affine binary Boolean functions are
exactly $f(x,y)=((x\oplus\alpha)\land(y\oplus\beta))\oplus\gamma$; it takes
the value $\lnot\gamma$ iff $x=\lnot\alpha$ and $y=\lnot\beta$.

If $\alpha=\beta=\gamma$, put $A_0\to\gamma_0\mid\gamma_1$ and
$A_i\to\gamma_\gamma\mid f(A_{i-1},A_{i-1})$ (realizing the fixed arguments and
the ground terms by auxiliary nonterminals). A tree of value $\lnot\gamma$
from $A_i$ must use the second alternative with both children of value
$\lnot\gamma$, so its least size $s_i$ satisfies $s_i\ge2s_{i-1}$.

Otherwise, if $\alpha\ne\gamma$ then $x\mapsto f(x,\gamma_{\lnot\beta})$ is
$x\mapsto x\oplus1$, and if $\alpha=\gamma\ne\beta$ then
$x\mapsto f(\gamma_{\lnot\alpha},x)$ is. Composing this negation gadget
with $f$ at the inputs and the output as needed gives a constant-size
2-context $\Gamma$ whose value is $1$ iff both arguments have value $1$. Put
$A_0\to\gamma_0\mid\gamma_1$ and $A_i\to\gamma_0\mid\Gamma(A_{i-1},A_{i-1})$
with auxiliary nonterminals for the inner nodes of $\Gamma$. Again the least
size of a value-$1$ tree from $A_i$ at least doubles with $i$.

In both cases each level adds a constant number of nonterminals and rules,
and every nonterminal derives a tree of constant size (via $\gamma_0$ or
$\gamma_\gamma$ at the level below). There are no unit rules: an alternative
$A_i\to\gamma_c$ is written as a copy of the top rule of $\gamma_c$.
\end{proof}

Theorem~\ref{thm:D} concerns representatives only. Section~\ref{sec:lower}
lifts it to characteristic data (Theorem~\ref{thm:general} and
Corollary~\ref{cor:general}).

\section{Distributional reconstruction and characteristic data}
\label{sec:learn}

\begin{definition}[The operator $\B_h$]\label{def:learner}
For finite $S\subseteq\T$ let $\Sub(S)$ be the set of subtrees of members
of $S$. For $t,u\in\Sub(S)$ let $t\sim u$ if $h(t)=h(u)$ and $c[t],c[u]\in S$
for some context $c$, and let $\equiv$ be the reflexive--transitive closure
of $\sim$ on $\Sub(S)$. $\B_h(S)$ has the $\equiv$-classes as nonterminals,
a rule $[t]\to f([t_1],\dots,[t_k])$ for each $t=f(t_1,\dots,t_k)\in\Sub(S)$,
and start symbols $\{[t]:t\in S\}$. ($\B_h(\emptyset)$ generates
$\emptyset$.)
\end{definition}

$\B_h$ depends only on $S$ and on the fixed observer.

\begin{theorem}[Soundness and monotonicity]\label{thm:sound}
Let $L\in\C_h$.
(1) If $S\subseteq L$ is finite then $L(\B_h(S))\subseteq L$.
(2) If $S\subseteq S'$ then $L(\B_h(S))\subseteq L(\B_h(S'))$.
\end{theorem}
\begin{proof}
(1) If $t\sim u$ then $c\in\D_L(t)\cap\D_L(u)$ and $h(t)=h(u)$, so
$\D_L(t)=\D_L(u)$; hence all members of one $\equiv$-class have the same
distribution. We show by induction on derivations that every tree $s$
derived from a class $X$ satisfies $\D_L(s)=\D_L(t)$ for the members $t$ of
$X$. If the last rule is $X\to f(X_1,\dots,X_k)$, it comes from some
$t=f(t_1,\dots,t_k)\in X$ with $t_j\in X_j$; the subtrees $s_j$ derived from
the $X_j$ satisfy $\D_L(s_j)=\D_L(t_j)$ by induction, and
Lemma~\ref{lem:congruence} gives $\D_L(s)=\D_L(t)$. A start class contains
some $t_0\in S\subseteq L$, so $\hole\in\D_L(t_0)=\D_L(s)$, i.e.\ $s\in L$.

(2) $\Sub(S)\subseteq\Sub(S')$ and $\sim_S\subseteq\sim_{S'}$, so
$[t]_S\mapsto[t]_{S'}$ is well defined and maps rules to rules and start
symbols to start symbols; derivations are mapped to derivations.
\end{proof}

\begin{proposition}[Update time]\label{prop:time}
$\B_h(S)$ can be computed in time $O(r\,n_S\log n_S)$, where
$n_S=\sum_{t\in S}\size t$, for a fixed observer given by tables. It has at
most $n_S$ rules.
\end{proposition}
\begin{proof}
Assign identifiers to distinct subtrees bottom-up, using as key the label and
the identifiers of the children (exact comparison in a balanced search
tree). Assign identifiers to the context of every node occurrence top-down:
the root gets $\hole$, and the $j$-th child of a node labelled $f$ gets the
key consisting of the identifier of the parent's context, $f$, $j$, and the
identifiers of the other children. Two occurrences have equal contexts iff
their identifiers are equal, by induction on the depth of the hole, because
a context with a hole of positive depth decomposes uniquely as its parent
context and one layer. Compute $h$ bottom-up by table lookup. For each pair
(context identifier, value) merge the subtree identifiers occurring there
with union--find. There are $n_S$ occurrences and keys of length $O(r)$.
\end{proof}

Let $G$ be an RTG for $L$ with all nonterminals productive. Its \emph{typed
refinement} $G\times h$ has nonterminals $(A,p)$, rules
$(A,p)\to f((A_1,p_1),\dots,(A_k,p_k))$ for $A\to f(A_1,\dots,A_k)$ in $G$
with $f^{\A}(p_1,\dots,p_k)=p$, and start symbols $(S_0,p)$. By induction
$L_{G\times h}((A,p))=L_G(A)\cap h^{-1}(p)$. Let $G^h$ be its trim: the
realized pairs reachable from a start symbol, with $N$ states and $P'$ rules.
Then $N\le\mu\le mq$, $P'\le\sum_{\rho}q^{\mathrm{arity}(\rho)}\le Pq^r$,
and $L(G^h)=L$, since annotating a derivation of $t\in L$ with the values of
its subtrees yields a derivation of $G\times h$ all of whose states are
realized and reachable.

For each state $x$ fix a least tree $\rho_x\in L_{G^h}(x)$, so
$\size{\rho_x}\le\tau(G,h)$. Fix a shortest sequence of states
$z=x_0,x_1,\dots,x_\ell=x$ from a start state $z$, where each $x_{i+1}$ is a
child in a rule with left-hand side $x_i$; then $\ell\le N-1$. Filling the
siblings along this sequence with their representatives gives a context
$c_x$ with $\size{c_x}\le\ell(1+(r-1)\tau)$ and $c_x[s]\in L$ for all
$s\in L_{G^h}(x)$; for start states $c_x=\hole$. Define
\[
K(G,h)=\{c_x[\rho_x]:x\}\cup
\{c_x[f(\rho_{x_1},\dots,\rho_{x_k})]: x\to f(x_1,\dots,x_k)\text{ a rule of }G^h\}.
\]

\begin{theorem}[Characteristic samples]\label{thm:charsample}
Let $L\in\C_h^{\mathrm{reg}}$ and let $G$ be any RTG for $L$ with all
nonterminals productive. Then $K=K(G,h)$ is a characteristic sample for
$\B_h$ and $L$, with $\#K\le N+P'$ and
\[
\nrm K\le(N+P')\,N\,(1+r\tau)\le(mq+Pq^r)\,mq\,(1+r\tau),
\qquad \tau=\tau(G,h).
\]
\end{theorem}
\begin{proof}
$K\subseteq L$ by construction. Let $K\subseteq S\subseteq L$. By
Theorem~\ref{thm:sound}, $L(\B_h(S))\subseteq L$ and
$L(\B_h(K))\subseteq L(\B_h(S))$, so it suffices to show
$L\subseteq L(\B_h(K))$. Let $\phi(x)=[\rho_x]$, a class of $\B_h(K)$
because $\rho_x$ is a subtree of $c_x[\rho_x]\in K$. For a rule
$x\to f(x_1,\dots,x_k)$ of $G^h$, where $x=(A,p)$ and $x_j=(A_j,p_j)$, the
tree $s=f(\rho_{x_1},\dots,\rho_{x_k})$ belongs to $\Sub(K)$, both $c_x[s]$
and $c_x[\rho_x]$ belong to $K$, and $h(s)=f^{\A}(p_1,\dots,p_k)=p=h(\rho_x)$.
Hence $s\sim\rho_x$, and $\B_h(K)$ contains the rule
$[s]=\phi(x)\to f(\phi(x_1),\dots,\phi(x_k))$. For a start state $x$,
$\rho_x=c_x[\rho_x]\in K$, so $\phi(x)$ is a start symbol. Thus $\phi$ maps
derivations of $G^h$ to derivations of $\B_h(K)$, and $L=L(G^h)\subseteq
L(\B_h(K))$. Each element of $K$ has size at most
$(N-1)(1+(r-1)\tau)+1+r\tau\le N(1+r\tau)$.
\end{proof}

\begin{corollary}\label{cor:linear}
If $h$ is a linear group observer, then every $L\in\C_h^{\mathrm{reg}}$ and
every RTG $G$ for $L$ with all nonterminals productive admit a
characteristic sample for $\B_h$ with
$\nrm K\le(\mu+Pq^r)\,\mu\,\bigl(1+r\theta+r(\kappa-1)\mu(1+(r-1)\theta)\bigr)$.
For fixed $\Sigma$ and $h$ this is $O(\nrm G^3(\theta(G)+1))$.
\end{corollary}
\begin{proof}
Combine Theorems~\ref{thm:A} and~\ref{thm:charsample}, using $N\le\mu\le mq$
and $m,P\le\nrm G$.
\end{proof}

\begin{remark}\label{rem:limit}
Applying $\B_h$ to the content of a text yields, from some point on, only
grammars for $L$ (behaviourally correct identification). The conservative
variant, which keeps its hypothesis while every new datum is generated by it,
TxtEx-identifies $\C_h^{\mathrm{reg}}$: its hypotheses are always sound; if
it changes infinitely often it eventually changes on a content containing
$K$, after which the hypothesis is $L$ and never changes again; if it stops
changing at $H$ then $L(H)\subseteq L$ and no element of $L\setminus L(H)$
ever appears, so $L(H)=L$. The size of $K$ is a property of the target
presentation; the operator never sees $G$.
\end{remark}

\begin{example}\label{ex:L1}
Let $\Sigma=\{a,b,g,f\}$ and $h_\land$ be as in Section~\ref{sec:lower},
and let $L_1$ be the set of trees with all leaves at depth $1$:
\[
L_1=\{g(a),\,g(b),\,f(a,a),\,f(a,b),\,f(b,a),\,f(b,b)\}.
\] For the grammar $A_0\to a\mid b$,
$A_1\to g(A_0)\mid f(A_0,A_0)$ the sample $K(G,h_\land)$ is all of $L_1$.
In $\B_{h_\land}(L_1)$ the five trees of value $0$ share the context
$\hole$ and form one class $Z$; $f(b,b)$, $a$ and $b$ form singleton
classes. The rules are
\begin{gather*}
Z\to g([a])\mid g([b])\mid f([a],[a])\mid f([a],[b])\mid f([b],[a]),\\
[f(b,b)]\to f([b],[b]),
\end{gather*}
together with $[a]\to a$ and $[b]\to b$, and the start classes are $Z$ and
$[f(b,b)]$; the hypothesis generates $L_1$. Without $f(b,b)$ in the
sample the class $[f(b,b)]$ disappears and the hypothesis is
$L_1\setminus\{f(b,b)\}$. Section~\ref{sec:lower} shows that no learner
can avoid seeing the corresponding tree $b_n$, whose size grows
exponentially with $n$.
\end{example}

\section{An exponential lower bound for every learner}\label{sec:lower}

\subsection{A family with a unary symbol}\label{subsec:unary}

Let $\Sigma=\{a,b,g,f\}$ with $a,b$ nullary, $g$ unary and $f$ binary. Let
$h_\land$ and $h_\oplus$ be the observers on $\{0,1\}$ with $a\mapsto0$,
$b\mapsto1$, $g^{\A}\equiv0$, and $f^{\A}=\land$, respectively
$f^{\A}=\oplus$. The observer $h_\oplus$ is affine, hence a linear group
observer.

For $n\ge0$ let $L_n$ be the set of trees all of whose leaves have depth
exactly $n$, let $b_0=b$ and $b_i=f(b_{i-1},b_{i-1})$, so that
$\size{b_n}=2^{n+1}-1$, and let $L_n^-=L_n\setminus\{b_n\}$.

\begin{lemma}\label{lem:family}
(1) $L_0=\{a,b\}$ and $L_i=\{g(u):u\in L_{i-1}\}\cup\{f(u,v):u,v\in
L_{i-1}\}$. (2) The RTG $G_n$: $A_0\to a\mid b$,
$A_i\to g(A_{i-1})\mid f(A_{i-1},A_{i-1})$, start $A_n$, generates $L_n$; the
RTG $G_n^-$ with the rules of $A_0,\dots,A_{n-1}$ together with $B_0\to a$
and $B_i\to g(A_{i-1})\mid f(B_{i-1},A_{i-1})\mid f(A_{i-1},B_{i-1})$
$(1\le i\le n)$, start $B_n$, generates $L_n^-$. Both are reduced, have at
most $2n+1$ nonterminals and $5n+1$ rules ($n+1$ and $2n+2$ for $G_n$), and
$\theta(G_n)=\theta(G_n^-)=n+1$.
(3) $b_n$ is the only tree of $L_n$ of $h_\land$-value $1$; hence
$L_n^-=L_n\cap h_\land^{-1}(0)$ and $\tau(G_n,h_\land)=2^{n+1}-1$.
\end{lemma}
\begin{proof}
(1) is immediate from the definition of depth. (2) $L(A_i)=L_i$ by (1). By
induction $L(B_i)=L_i\setminus\{b_i\}$: $g(u)\ne b_i$, and
$f(u,v)\ne b_i$ iff $u\ne b_{i-1}$ or $v\ne b_{i-1}$. Every $A_i$ and $B_i$
derives $g^i(a)$ (size $i+1$), and no tree of $L_i$ is smaller, since it has a
leaf at depth $i$. $A_i$ $(i<n)$ is reachable through $B_{i+1}\to g(A_i)$,
and $B_i$ through $B_{i+1}\to f(B_i,A_i)$. (3) A tree with a $g$ has value
$0$ at that node and hence at every ancestor, since $0\land x=0$; an
$f$-tree has value $1$ iff all leaves are $b$.
\end{proof}

\begin{lemma}\label{lem:subst}
(1) $L_n$ is $h$-substitutable for every observer $h$ (in particular for the
one-element observer). (2) If $L\in\C_h$ and $F$ is a set of values then
$L\cap h^{-1}(F)\in\C_h$. Hence $L_n,L_n^-\in\C_{h_\land}^{\mathrm{reg}}$.
(3) For $n\ge2$, $L_n^-\notin\C_{h_\oplus}$.
\end{lemma}
\begin{proof}
(1) Call $t$ $k$-balanced if all its leaves have depth $k$ in $t$. If
$c[t]\in L_n$ and the hole of $c$ has depth $d$, then $t$ is
$(n-d)$-balanced and all other leaves of $c$ have depth $n$. Conversely, if
$t$ is $k$-balanced and $c$ has its hole at depth $n-k$ and all other leaves
at depth $n$, then $c[t]\in L_n$. Hence $\D_{L_n}(t)$ is empty or equals a set
depending only on $k$, and two trees sharing a context have the same $k$.

(2) $\D_{L\cap h^{-1}(F)}(t)=\{c\in\D_L(t):h_c(h(t))\in F\}$. If
$h(t)=h(u)$ and $t,u$ share a context in $L\cap h^{-1}(F)$, they share it in
$L$, so $\D_L(t)=\D_L(u)$, and the filters coincide because they depend on
$t$ only through $h(t)$. Regularity of $L_n^-$ is
Lemma~\ref{lem:family}(2).

(3) Let $t=b_{n-1}$ and $u=g^{n-1}(a)$. Both have $h_\oplus$-value $0$
($b_{n-1}$ has $2^{n-1}$ leaves $b$, an even number since $n\ge2$). The
context $f(\hole,g^{n-1}(a))$ lies in $\D_{L_n^-}(t)\cap\D_{L_n^-}(u)$, while
$f(\hole,b_{n-1})$ lies in $\D_{L_n^-}(u)$ but not in $\D_{L_n^-}(t)$.
\end{proof}

\begin{theorem}\label{thm:C}
Let $n\ge0$.
\begin{enumerate}
\item Let $\B$ be any set-driven operator with characteristic samples for
both $L_n$ and $L_n^-$ (for instance, any set-driven operator with
characteristic samples for every member of $\C_{h_\land}^{\mathrm{reg}}$,
such as $\B_{h_\land}$). Every characteristic sample $K$ of $L_n$ for $\B$
contains $b_n$, so $\nrm K\ge2^{n+1}-1$.
\item Let $M$ be any learner that TxtEx-identifies $L_n$ and $L_n^-$. Every
locking sequence of $M$ for $L_n$ contains $b_n$.
\end{enumerate}
The grammars $G_n,G_n^-$ have size $O(n)$ and thickness $n+1$; $\Sigma$
and $h_\land$ do not depend on $n$.
\end{theorem}
\begin{proof}
(1) Suppose $K\subseteq L_n^-$ and let $K^-$ be a characteristic sample of
$L_n^-$. The set $S=K\cup K^-$ satisfies $K\subseteq S\subseteq L_n$ and
$K^-\subseteq S\subseteq L_n^-$, so $L(\B(S))=L_n$ and $L(\B(S))=L_n^-$, a
contradiction. Neither soundness nor monotonicity of $\B$ is used.

(2) Let $\sigma$ be a locking sequence for $L_n$ with all its elements in
$L_n^-$, and let $T$ be a text for $L_n^-$. Then $\sigma T$ is a text for
$L_n^-$, so $M(\sigma T[k])$ is eventually a grammar for $L_n^-$. But
$T[k]$ consists of elements of $L_n$, so $M(\sigma T[k])=M(\sigma)$ is a
grammar for $L_n\ne L_n^-$.
\end{proof}

The bound concerns the total number of expanded nodes. It is not a lower
bound on the number of examples, on running time, or on DAG-compressed
input: $b_n$ has a DAG with $n+1$ nodes.

\begin{corollary}[Same carrier, same signature]\label{cor:sep}
For $\Sigma=\{a,b,g,f\}$ and the carrier $\{0,1\}$ with the same values of
$a,b,g$, the observer with $f^{\A}=\oplus$ admits characteristic samples of
total size $O(\nrm G^3(\theta+1))$ for every member of its class and every
presentation (Corollary~\ref{cor:linear}), whereas for $f^{\A}=\land$ there
are presentations of size $O(n)$ and thickness $n+1$ for which every
learner needs a datum of size $2^{n+1}-1$ (Theorem~\ref{thm:C}). The
targets $L_n$ belong to both classes; $L_n^-$ belongs only to the second
(Lemma~\ref{lem:subst}).
\end{corollary}

\begin{remark}
The argument is the tree analogue of the rare-type argument of
\cite[Proposition rare-type]{KuriyamaClass}, with $L^{\setminus m}$
replaced by $L\cap h^{-1}(F)$. For strings typed onto the two-element
semilattice, data are polynomial when exactly one letter has the identity
type \cite[Theorem~B]{KuriyamaClass}. Here only the leaf $b$ has the
identity value $1$, and the data are exponential, because the branching
symbol requires all leaves to agree. The two settings differ (concatenation
is associative, $f$ is a free symbol), so this shows that the string
boundary does not transfer, not that it is wrong. A three-element observer
with $f(1,1)=1$ and value $2$ otherwise, and the family where each level
contains $g^i(a)$ and $f$-trees over the level below, gives the same bound;
that family is $h$-substitutable (by the argument of
Lemma~\ref{lem:subst}, since a $g$-node lies only above a pure $g$-chain)
but, for $n\ge1$, not substitutable outright: $a$ and $b$ share an
$f$-context with all other leaves $a$, whereas only $a$ occurs in the context
$g^n(\hole)$.
\end{remark}

\subsection{Without a unary symbol}\label{subsec:marker}

In $L_n$ the symbol $g$ supplies, at every level, a short tree of value $0$
that fills a level position. We now show that it is not needed: the bound
holds over $\Sigma'=\{a,b,f\}$, the signature of
Proposition~\ref{prop:andxor}.

\begin{remark}[Direct substitutes fail]\label{rem:g}
Over $\Sigma'$ the two most direct substitutes for $g$ fail
$h_\land$-substitutability. (i) Padding by $f(x,a)$, i.e.\
$A_0\to a\mid b$, $A_i\to f(A_{i-1},P)\mid f(A_{i-1},A_{i-1})$, $P\to a$:
for $n=2$, the trees $a$ and $f(a,a)$ have value $0$ and share the context
$f(f(a,a),\hole)$, whereas $f(f(\hole,b),a)$ accepts $a$ but not $f(a,a)$.
(ii) The language of trees all of whose $b$-leaves have depth $n$: for
$n=2$, $f(a,a)$ and $f(f(a,a),f(b,b))$ have value $0$ and share $\hole$,
whereas $f(\hole,a)$ accepts only the first. In both cases a padding tree
and a level tree occupy the same position. The family below separates the
two kinds of positions by a marker leaf.
\end{remark}

Let $h_\land$ and $h_\oplus$ now denote the observers of
Proposition~\ref{prop:andxor} on $\Sigma'$ ($a\mapsto0$, $b\mapsto1$,
$f^{\A}=\land$, respectively $\oplus$). Put $M_0=\{b\}$ and, for $k\ge1$,
\[
I_k=\{f(u,v):u,v\in M_{k-1}\},\qquad
M_k=\{f(x,b):x\in I_k\}\cup\{f(u,a):u\in M_{k-1}\}.
\]
Let $\beta_0=b$, $\beta_k=f(f(\beta_{k-1},\beta_{k-1}),b)$, so
$\size{\beta_k}=2^{k+2}-3$, and $M_n^-=M_n\setminus\{\beta_n\}$.

\begin{lemma}\label{lem:marker-grammar}
Let $n\ge2$. (1) The RTG $H_n$ with $A_0\to b$, $P_a\to a$, $P_b\to b$ and,
for $1\le k\le n$, $C_k\to f(A_{k-1},A_{k-1})$ and
$A_k\to f(C_k,P_b)\mid f(A_{k-1},P_a)$, start $A_n$, is reduced and
generates $M_n$; it has $2n+3$ nonterminals and $3n+3$ rules.
(2) The RTG $H_n^-$ with the rules of $A_0,\dots,A_{n-1}$,
$C_1,\dots,C_{n-1}$, $P_a$, $P_b$, the rule $B_1\to f(A_0,P_a)$ and, for
$2\le k\le n$, $D_k\to f(B_{k-1},A_{k-1})\mid f(A_{k-1},B_{k-1})$ and
$B_k\to f(D_k,P_b)\mid f(A_{k-1},P_a)$, start $B_n$, is reduced and
generates $M_n^-$; it has $4n$ nonterminals and $7n-3$ rules.
(3) $\theta(H_n)=\theta(H_n^-)=4n-1$.
(4) $\beta_n$ is the only tree of $M_n$ of $h_\land$-value $1$, so
$M_n^-=M_n\cap h_\land^{-1}(0)$ and $\tau(H_n,h_\land)\ge2^{n+2}-3$.
\end{lemma}
\begin{proof}
(1) $L(C_k)=I_k$ and $L(A_k)=M_k$ by induction. (2) By induction
$L(B_k)=M_k\setminus\{\beta_k\}$ and $L(D_k)=I_k\setminus
\{f(\beta_{k-1},\beta_{k-1})\}$: $f(u,a)\ne\beta_k$ always, $f(x,b)=\beta_k$
iff $x=f(\beta_{k-1},\beta_{k-1})$, and $f(u,v)\ne f(\beta_{k-1},\beta_{k-1})$
iff $u\ne\beta_{k-1}$ or $v\ne\beta_{k-1}$; for $k=1$, $M_1=\{f(f(b,b),b),
f(b,a)\}$ and $\beta_1=f(f(b,b),b)$. Reachability is immediate from the
rules. (3) The least tree of $M_k$ is $f(\cdots f(b,a)\cdots,a)$ of size
$2k+1$, since each level adds at least two nodes; the least tree of $I_k$,
and of $L(D_k)$ for $k\ge2$, has size $1+2(2k-1)=4k-1$. The maximum,
$4n-1$, is attained at $C_n$, respectively $D_n$. (4) $h_\land(f(u,a))=0$ and
$h_\land(f(f(u,v),b))=h_\land(u)\land h_\land(v)$.
\end{proof}

\begin{lemma}\label{lem:marker-subst}
(1) For every $n\ge0$, $M_n$ is substitutable outright, hence
$h$-substitutable for every observer $h$, and $M_n^-\in
\C_{h_\land}^{\mathrm{reg}}$. (2) For $n\ge2$, $M_n^-\notin\C_{h_\oplus}$.
\end{lemma}
\begin{proof}
(i) \emph{Disjointness.} The sets $\{a\}$, $M_k$ $(k\ge0)$ and $I_k$
$(k\ge1)$ are pairwise disjoint. Indeed $a$ belongs to none of the others,
$M_0=\{b\}$ contains no $f$-rooted tree, and if $t=f(x,y)\in M_j\cap I_k$
then $y\in\{a,b\}\cap M_{k-1}$, which forces $y=b$, $k=1$ and $t=f(b,b)$;
but $f(b,b)\notin M_j$ because $b\notin I_j$.
Disjointness of $M_j$ and $M_k$, and of $I_j$ and $I_k$, for $j\ne k$
follows by induction on the size of $t$, looking at the second child ($a$ or
$b$) and then at the first.

(ii) \emph{Roles.} Call a context $c$ valid if $c[t_0]\in M_n$ for some
$t_0$. Assign roles to the nodes on the path from the root of $c$ to its hole:
the root has role $\mathrm{lev}_n$. A node of role $\mathrm{lev}_k$
$(k\ge1)$ has the form $f(x,y)$. If the hole lies in $x$, then $x$ has role
$\mathrm{inn}_k$ when $y=b$ and $\mathrm{lev}_{k-1}$ when $y=a$. If the hole
lies in $y$, then $y$ has role $\mathrm{mrk}_b$ when $x\in I_k$ and
$\mathrm{mrk}_a$ when $x\in M_{k-1}$; by (i) exactly one of these holds, and
validity guarantees that the alternatives listed are the only ones. Both
children of a node of role $\mathrm{inn}_k$ have role $\mathrm{lev}_{k-1}$.
Nodes of role $\mathrm{lev}_0$, $\mathrm{mrk}_a$, $\mathrm{mrk}_b$ are leaves.
Let $\rho(c)$ be the role of the hole and set $F(\mathrm{lev}_k)=M_k$,
$F(\mathrm{inn}_k)=I_k$, $F(\mathrm{mrk}_a)=\{a\}$,
$F(\mathrm{mrk}_b)=\{b\}$.

\emph{Claim:} for valid $c$ and every tree $s$, $c[s]\in M_n$ iff
$s\in F(\rho(c))$. Proceed from the hole upwards. The off-path child of each
ancestor is the same as in $c[t_0]$. For an ancestor of role $\mathrm{lev}_k$
the membership in $M_k$ is equivalent, by (i), to the membership of its
on-path child in the set prescribed by that child's role (for instance, if
the hole is in $y$ and $x\in I_k$, then $f(x,y)\in M_k$ iff $y=b$, since
$x\notin M_{k-1}$). For an ancestor of role $\mathrm{inn}_k$ the off-path
child lies in $M_{k-1}$, so the membership in $I_k$ is equivalent to that of
the on-path child in $M_{k-1}$.

Hence $\D_{M_n}(s)=\{c\text{ valid}:s\in F(\rho(c))\}$. By (i), the roles
$\rho$ with $s\in F(\rho)$ are $\{\mathrm{lev}_0,\mathrm{mrk}_b\}$ for
$s=b$, $\{\mathrm{mrk}_a\}$ for $s=a$, $\{\mathrm{lev}_k\}$ for $s\in M_k$
$(k\ge1)$ and $\{\mathrm{inn}_k\}$ for $s\in I_k$. If $s,s'$ share a context
$c$, both lie in $F(\rho(c))$, so they have the same set of roles and
$\D_{M_n}(s)=\D_{M_n}(s')$. The statement on $M_n^-$ follows from
Lemma~\ref{lem:marker-grammar}(4) and Lemma~\ref{lem:subst}(2).

(2) Under $h_\oplus$ we have $h_\oplus(f(u,a))=h_\oplus(u)$ and
$h_\oplus(f(f(u,v),b))=h_\oplus(u)\oplus h_\oplus(v)\oplus1$, so every tree
of every $M_k$ has value $1$. Let $t=\beta_{n-1}$ and
$u=f(\cdots f(b,a)\cdots,a)\in M_{n-1}$, which differ since $n-1\ge1$. The
context $f(\hole,a)$ lies in $\D_{M_n^-}(t)\cap\D_{M_n^-}(u)$, whereas
$f(f(\hole,\beta_{n-1}),b)$ lies in $\D_{M_n^-}(u)$ but not in
$\D_{M_n^-}(t)$.
\end{proof}

\begin{theorem}\label{thm:C2}
Let $n\ge2$. Over $\Sigma'=\{a,b,f\}$ with $h_\land$, the conclusions of
Theorem~\ref{thm:C} hold for the pair $(M_n,M_n^-)$ with $\beta_n$ in place
of $b_n$: every characteristic sample of $M_n$, for every set-driven
operator with characteristic samples for both $M_n$ and $M_n^-$, and every
locking sequence of $M_n$, for every learner that TxtEx-identifies both,
contains $\beta_n$, of size $2^{n+2}-3$. The grammars $H_n,H_n^-$ have
$O(n)$ rules and thickness $4n-1$.
\end{theorem}
\begin{proof}
Lemmas~\ref{lem:marker-grammar} and~\ref{lem:marker-subst} give the
hypotheses used in the proof of Theorem~\ref{thm:C}, which applies
verbatim.
\end{proof}

\begin{corollary}\label{cor:sep2}
On the signature $\{a,b,f\}$ with $a\mapsto0$, $b\mapsto1$, the observer
$f^{\A}=\oplus$ admits characteristic samples of total size
$O(\nrm G^3(\theta+1))$ for every member of its class and every
presentation, whereas for $f^{\A}=\land$ there are presentations of size
$O(n)$ and thickness $4n-1$ for which every learner needs a datum of size
$2^{n+2}-3$. Thus the two observers of Proposition~\ref{prop:andxor},
which separate typed representatives, also separate characteristic data.
\end{corollary}

\subsection{\texorpdfstring{All non-affine two-element observers on $\{a,b,f\}$}{All non-affine two-element observers on {a,b,f}}}
\label{subsec:dichotomy}

The proof of Lemma~\ref{lem:marker-subst} uses only a syntactic property of
the grammar, which we now isolate.

\begin{lemma}[Role lemma]\label{lem:role}
Let $G$ be an RTG with start symbol $S_0$ whose nonterminals are all
productive, such that
\begin{itemize}
\item[(D)] distinct rules have distinct right-hand sides: if
$X\to f(Y_1,\dots,Y_k)$ and $X'\to f(Y_1,\dots,Y_k)$ are rules then $X=X'$;
\item[(R)] if $X\to f(Y_1,\dots,Y_k)$ and $X\to f(Z_1,\dots,Z_k)$ are
distinct rules, then $Y_i\ne Z_i$ for at least two indices $i$.
\end{itemize}
Then $L(G)$ is substitutable, hence $h$-substitutable for every observer
$h$.
\end{lemma}
\begin{proof}
By (D) and induction on $t$, every tree $t$ belongs to $L_G(X)$ for at most
one nonterminal $X$, which we denote $\nu(t)$: if $t=f(t_1,\dots,t_k)$ is
derived by $X\to f(Y_1,\dots,Y_k)$ then $Y_i=\nu(t_i)$, so the right-hand
side, and by (D) the left-hand side, is determined by $t$.

\emph{Claim.} For every nonterminal $Z$ and every context $c$ with
$c[t_0]\in L_G(Z)$ for some $t_0$, there is a nonterminal $X_Z(c)$ such that
$c[s]\in L_G(Z)$ iff $s\in L_G(X_Z(c))$, for all trees $s$. We use induction
on the depth of the hole. For $c=\hole$ take $X_Z(c)=Z$. Otherwise
$c=f(t_1,\dots,t_{j-1},c',t_{j+1},\dots,t_k)$, and $c[s]\in L_G(Z)$ iff some
rule $Z\to f(Y_1,\dots,Y_k)$ satisfies $t_i\in L_G(Y_i)$ for $i\ne j$ and
$c'[s]\in L_G(Y_j)$. The first condition forces $Y_i=\nu(t_i)$ for $i\ne j$;
two distinct rules satisfying it would agree outside position $j$,
contradicting (R). Hence exactly one rule satisfies it (one exists because
of $t_0$), $c'[t_0]\in L_G(Y_j)$, and the claim follows from the induction
hypothesis applied to $Y_j$ and $c'$.

Applying the claim with $Z=S_0$, we get
$\D_{L(G)}(s)=\{c:c\text{ valid},\ \nu(s)=X_{S_0}(c)\}$, where $c$ is valid if
$c[t_0]\in L(G)$ for some $t_0$. If $s$ and $s'$ share a context $c$, then
$\nu(s)=X_{S_0}(c)=\nu(s')$, and therefore $\D_{L(G)}(s)=\D_{L(G)}(s')$.
\end{proof}

\begin{remark}\label{rem:reversible}
Read as a bottom-up tree automaton with states $N$ and the single final state
$S_0$, condition (D) says that the automaton is deterministic and (R) that it
is reset-free: two transitions on the same symbol that differ in exactly one
argument state lead to different states. Deterministic reset-free automata
with one final state are the zero-reversible tree automata of Sakakibara
\cite{Sakakibara1992}, studied for inference by López, Sempere and
García \cite{LopezSempereGarcia2004}, who characterize the
$k$-reversible tree languages by a condition on trees placed in a common
context \cite[Theorem~3.4]{LopezSempereGarcia2004}. Lemma~\ref{lem:role} is
therefore essentially known; we include the short proof because we use it in
exactly this form, and because we consulted only an imperfect copy of
\cite{LopezSempereGarcia2004}. For strings, the relation between
substitutable and reversible languages is discussed in
\cite{ClarkEyraud2007}. What is new below is the use of such grammars to
build compact, thin targets with a rare value under a fixed observer.
\end{remark}
 The grammar $G_n$ of Lemma~\ref{lem:family} satisfies (D)
and (R), and so does $H_n$ once $P_b$ is identified with $A_0$; this gives
second proofs of Lemmas~\ref{lem:subst}(1) and~\ref{lem:marker-subst}(1).

\begin{theorem}[Data dichotomy on $\{a,b,f\}$]\label{thm:dichotomy}
Let $\Sigma'=\{a,b,f\}$ and let $h$ be an observer into a two-element
algebra with $h(a)\ne h(b)$; write $h(a)=0$ and $h(b)=1$.
\begin{enumerate}
\item If $f^{\A}$ is affine over $\mathbb Z_2$, every
$L\in\C_h^{\mathrm{reg}}$ and every RTG $G$ for $L$ with all nonterminals
productive admit a characteristic sample for $\B_h$ of total size
$O(\nrm G^3(\theta(G)+1))$.
\item Otherwise, for every $n\ge1$ there is an RTG $G_n$ satisfying (D)
and (R), with at most $4n+2$ rules and $\theta(G_n)\le8n$, such that
$L(G_n)\in\C_h^{\mathrm{reg}}$ and the following hold. Every characteristic
sample of $L(G_n)$, for every set-driven operator with characteristic
samples throughout $\C_h^{\mathrm{reg}}$, contains a tree with $2^{n+2}-3$
nodes. Every locking sequence of $L(G_n)$, for every learner that
TxtEx-identifies $\C_h^{\mathrm{reg}}$, contains such a tree.
\end{enumerate}
\end{theorem}
\begin{proof}
(1) is Corollary~\ref{cor:linear}.

(2) As in the proof of Theorem~\ref{thm:D},
$f^{\A}(x,y)=((x\oplus\alpha)\land(y\oplus\beta))\oplus\gamma$ for some
$\alpha,\beta,\gamma\in\{0,1\}$. It suffices to find $G_n$ satisfying (D)
and (R), with the stated size and thickness, such that some value $r$ is
taken by exactly one tree $\beta_n$ of $L(G_n)$, of size $2^{n+2}-3$.
Indeed, $L=L(G_n)$ is then in $\C_h^{\mathrm{reg}}$ by
Lemma~\ref{lem:role}, $L^-=L\cap h^{-1}(1\oplus r)=L\setminus\{\beta_n\}$ is
in $\C_h^{\mathrm{reg}}$ by Lemma~\ref{lem:subst}(2), and the proof of
Theorem~\ref{thm:C} applies to the pair $(L,L^-)$.

\emph{Symmetries.} Let $\pi$ exchange the letters $a$ and $b$ in every tree
and put $h^\pi(t)=1\oplus h(\pi(t))$; let $\mu$ exchange the two children of
every $f$-node and put $h^\mu(t)=h(\mu(t))$. Both are observers on
$\Sigma'$ with $a\mapsto0$, $b\mapsto1$, and their operations have the
parameters $(1\oplus\alpha,1\oplus\beta,1\oplus\gamma)$ and
$(\beta,\alpha,\gamma)$, respectively. Applying $\pi$ (or $\mu$) to the
rules of a grammar preserves its size, its thickness and conditions (D) and
(R), and maps the unique tree of value $r$ for $h$ to the unique tree of
value $1\oplus r$ (or $r$) for $h^\pi$ (or $h^\mu$). The orbits of
$(\alpha,\beta,\gamma)$ under these two involutions are
$\{000,111\}$, $\{001,110\}$ and $\{010,011,100,101\}$, so it suffices to
treat $(0,0,0)$, $(0,0,1)$ and $(0,1,0)$, i.e.\ $x\land y$,
$\lnot(x\land y)$ and $x\land\lnot y$.

\emph{Base families.} In all three cases $G_n$ has the rules $A_0\to b$ and
$P\to a$, start $A_n$, and for $1\le k\le n$:
\begin{center}
\begin{tabular}{lll}
$x\land y$: & $C_k\to f(A_{k-1},A_{k-1})$, &
$A_k\to f(C_k,A_0)\mid f(A_{k-1},P)$;\\
$\lnot(x\land y)$: & $C_k\to f(A_{k-1},A_{k-1})$,\
$E_k\to f(A_{k-1},P)$, &
$A_k\to f(C_k,A_0)\mid f(A_0,E_k)$;\\
$x\land\lnot y$: & $N_k\to f(A_0,A_{k-1})$, &
$A_k\to f(A_{k-1},N_k)\mid f(P,A_{k-1})$.
\end{tabular}
\end{center}
Thus each $A_k$ derives a \emph{branching gadget} $\Gamma(u,v)$ and a
\emph{padding gadget} $\Pi(u)$ with $u,v\in L(A_{k-1})$, namely
$\Gamma(u,v)=f(f(u,v),b)$, $f(f(u,v),b)$, $f(u,f(b,v))$ and
$\Pi(u)=f(u,a)$, $f(b,f(u,a))$, $f(a,u)$ in the three cases. A direct
computation gives $h(\Gamma(u,v))=h(u)\land h(v)$ and $h(\Pi(u))=0$ in each
case; for instance, for $\lnot(x\land y)$,
$h(f(f(u,v),b))=\lnot(\lnot(h(u)\land h(v))\land1)$ and
$h(f(b,f(u,a)))=\lnot(1\land\lnot(h(u)\land0))=0$. By induction, the only
tree of $L(A_k)$ of value $1$ is $\beta_k=\Gamma(\beta_{k-1},\beta_{k-1})$
with $\beta_0=b$, and $\size{\beta_k}=2\size{\beta_{k-1}}+3=2^{k+2}-3$.

Condition (D) holds by inspection, since the right-hand sides listed are
pairwise distinct. For (R), the only nonterminals with two rules are the
$A_k$, and their two right-hand sides differ in both argument positions
($C_k\ne A_{k-1}$ and $A_0\ne P$; $C_k\ne A_0$ and $A_0\ne E_k$;
$A_{k-1}\ne P$ and $N_k\ne A_{k-1}$). There are at most $4n+2$ rules.
The least tree of $L(A_k)$ is $\Pi^k(b)$, of size $2k+1$, $4k+1$ and $2k+1$
respectively. Hence $\theta(G_n)$ equals $4n-1$ (attained at $C_n$),
$\max(4n+1,8n-5)$ (at $A_n$ or $C_n$) and $2n+1$ (at $A_n$ and $N_n$); in
each case $\theta(G_n)\le8n$.
\end{proof}

\begin{corollary}\label{cor:dichotomy}
For $\Sigma'=\{a,b,f\}$ and an observer $h$ into a two-element algebra with
$h(a)\ne h(b)$, the following are equivalent:
(i) $f^{\A}$ is affine;
(ii) typed representatives are polynomial: $\tau(G,h)\le
p(\nrm G,\theta(G))$ for a polynomial $p$ and all RTGs $G$ with all
nonterminals productive;
(iii) $\B_h$ has characteristic samples for every member of
$\C_h^{\mathrm{reg}}$ whose total size is polynomial in $\nrm G$ and
$\theta(G)$ for every presentation $G$;
(iv) some set-driven operator has such characteristic samples.
\end{corollary}
\begin{proof}
(i)$\Rightarrow$(ii) and (ii)$\Rightarrow$(i) are Theorem~\ref{thm:D};
(i)$\Rightarrow$(iii) is Theorem~\ref{thm:dichotomy}(1);
(iii)$\Rightarrow$(iv) is trivial; (iv)$\Rightarrow$(i) follows from
Theorem~\ref{thm:dichotomy}(2), since $\nrm{G_n}\le3(4n+2)$ and
$\theta(G_n)\le8n$, whereas $2^{n+2}-3$ grows exponentially.
\end{proof}

\subsection{Two-element observers on arbitrary signatures}
\label{subsec:general}

The families of Theorem~\ref{thm:dichotomy} use leaves of both values. For
an arbitrary signature the values may be realized only by larger ground
terms, and their subterms could coincide with level trees. Starting the
levels from a sufficiently tall rare tree avoids this.

\begin{theorem}[Two-element dichotomy]\label{thm:general}
Let $\Sigma$ be a finite ranked alphabet, $\A$ a two-element
$\Sigma$-algebra and $h:\T\to\A$ onto.
\begin{enumerate}
\item If every operation of $\A$ is affine over $\mathbb Z_2$, every
$L\in\C_h^{\mathrm{reg}}$ and every RTG $G$ for $L$ with all nonterminals
productive admit a characteristic sample for $\B_h$ of total size
$O(\nrm G^3(\theta(G)+1))$.
\item Otherwise there is a constant $c_{\A}$ and, for every $n\ge1$, an RTG
$G_n$ with at most $4n+c_{\A}$ rules and $\theta(G_n)\le c_{\A}(n+1)$, such
that $L(G_n)\in\C_h^{\mathrm{reg}}$, every characteristic sample of
$L(G_n)$ for every set-driven operator with characteristic samples
throughout $\C_h^{\mathrm{reg}}$, and every locking sequence of $L(G_n)$ for
every learner that TxtEx-identifies $\C_h^{\mathrm{reg}}$, contains a tree
with at least $2^n$ nodes.
\end{enumerate}
\end{theorem}
\begin{proof}
(1) is Corollary~\ref{cor:linear}.

(2) \emph{Binary restriction.} Unary operations on two elements are
affine, so some $f\in\Sigma_k$ with $k\ge2$ is not. As in the proof of
Theorem~\ref{thm:D} there are positions $i\ne j$ and ground terms
$\gamma_l$ $(l\ne i,j)$ such that
$F(x,y)=f^{\A}(\dots,x,\dots,y,\dots)$, with $x$ at position $i$, $y$ at
position $j$ and $h(\gamma_l)$ elsewhere, is not affine; so
$F(x,y)=((x\oplus\alpha)\land(y\oplus\beta))\oplus\gamma$. Write $f[u,v]$
for the tree $f(\dots)$ with $u$ at position $i$, $v$ at position $j$ and
$\gamma_l$ at the other positions. Let $\kappa_0,\kappa_1$ be ground terms
with $h(\kappa_v)=v$.

\emph{Gadgets.} Exchanging the roles of $i$ and $j$ replaces
$(\alpha,\beta,\gamma)$ by $(\beta,\alpha,\gamma)$. Choose this orientation
and $e\in\{0,1\}$ such that
$(\alpha\oplus e,\beta\oplus e,\gamma\oplus e)\in\{000,001,010\}$ (the orbit
computation in the proof of Theorem~\ref{thm:dichotomy}), and put
$\mu_v=\kappa_{v\oplus e}$ and $r=1\oplus e$. Define $\Gamma$ and $\Pi$ as in
that proof, with $b$, $a$ replaced by $\mu_1$, $\mu_0$:
$\Gamma(u,v)=f[f[u,v],\mu_1]$ and $\Pi(u)=f[u,\mu_0]$ in the case $000$;
$\Gamma(u,v)=f[f[u,v],\mu_1]$ and $\Pi(u)=f[\mu_1,f[u,\mu_0]]$ in the case
$001$; $\Gamma(u,v)=f[u,f[\mu_1,v]]$ and $\Pi(u)=f[\mu_0,u]$ in the case
$010$. For $e=0$ the computation in the proof of
Theorem~\ref{thm:dichotomy}, which uses only the values of the arguments,
gives $h(\Gamma(u,v))=h(u)\land h(v)$ and $h(\Pi(u))=0$. For $e=1$ we have
$F(x,y)=\lnot F_0(\lnot x,\lnot y)$ for the base operation $F_0$, and the
markers have the complementary values; by induction on the gadget,
$h(\Gamma(u,v))=\lnot(\lnot h(u)\land\lnot h(v))$ and $h(\Pi(u))=1$. In
both cases $h(\Gamma(u,v))=r$ iff $h(u)=h(v)=r$, and $h(\Pi(u))\ne r$.

\emph{A tall base.} Let $\beta_0=\mu_1$ and
$\beta_{s+1}=\Gamma(\beta_s,\beta_s)$; all have value $r$, and the height
grows with $s$. Fix $J$ such that $\beta_J$ is taller than
$\kappa_0,\kappa_1$ and all $\gamma_l$, and let $Q$ be the finite set of
subterms of these trees and of $\beta_J$.

\emph{The grammar.} For each $s=g(s_1,\dots,s_m)\in Q$ let $G_n$ contain
a nonterminal $K_s$ with the single rule $K_s\to g(K_{s_1},\dots,K_{s_m})$.
Put $A_0=K_{\beta_J}$ and write $f[X,Y]$ for
$f(\dots)$ with $X$ at position $i$, $Y$ at position $j$ and $K_{\gamma_l}$
elsewhere. For $1\le m\le n$ add the rules of the base family, with $A_0$
in its marker role replaced by $K_{\mu_1}$ and $P$ by $K_{\mu_0}$:
\begin{center}
\begin{tabular}{ll}
$000$: & $C_m\to f[A_{m-1},A_{m-1}]$, \
$A_m\to f[C_m,K_{\mu_1}]\mid f[A_{m-1},K_{\mu_0}]$;\\
$001$: & $C_m\to f[A_{m-1},A_{m-1}]$, \ $E_m\to f[A_{m-1},K_{\mu_0}]$, \
$A_m\to f[C_m,K_{\mu_1}]\mid f[K_{\mu_1},E_m]$;\\
$010$: & $N_m\to f[K_{\mu_1},A_{m-1}]$, \
$A_m\to f[A_{m-1},N_m]\mid f[K_{\mu_0},A_{m-1}]$,
\end{tabular}
\end{center}
with start $A_n$. Then $L(A_0)=\{\beta_J\}$ and
$L(A_m)=\{\Gamma(u,v),\Pi(u):u,v\in L(A_{m-1})\}$, so by induction the only
tree of $L(A_m)$ of value $r$ is $\beta_{J+m}$, and
$\size{\beta_{J+m}}\ge2^m$.

\emph{Conditions (D) and (R).} $L(K_s)=\{s\}$. Every tree derived from a
nonterminal other than the $K_s$ contains a tree of $L(A_0)=\{\beta_J\}$ as
a proper subterm, so it is taller than $\beta_J$ and does not lie in $Q$.
Hence no rule outside the $K$-rules has the right-hand side of a $K$-rule
(such a rule would derive a tree of $Q$), the $K$-rules have pairwise
distinct right-hand sides, and the remaining right-hand sides are pairwise
distinct by inspection; this is (D). The $K_s$ have one rule each, and the
two rules of $A_m$ differ at positions $i$ and $j$: $\mu_0\ne\mu_1$
because their values differ, and for $m=1$ in the case $010$, $\beta_J\ne
\mu_0$ for the same reason; this is (R). All nonterminals are productive.

\emph{Conclusion.} By Lemma~\ref{lem:role}, $L=L(G_n)$ is substitutable,
and $L^-=L\cap h^{-1}(1\oplus r)=L\setminus\{\beta_{J+n}\}$ is in
$\C_h^{\mathrm{reg}}$ by Lemma~\ref{lem:subst}(2); the proof of
Theorem~\ref{thm:C} applies to $(L,L^-)$. Finally $G_n$ has at most
$4n+\size Q$ rules. The least tree of $L(A_m)$ is $\Pi^m(\beta_J)$, of
size at most $\size{\beta_J}+cm$, where $c$ bounds the number of nodes added
by a gadget; every other nonterminal of level $m$ derives a tree consisting
of at most two such trees and at most $c$ further nodes. Hence
$\theta(G_n)\le2(\size{\beta_J}+cn)+c$. The quantities $\size Q$,
$\size{\beta_J}$ and $c$ depend only on $\A$ and the chosen ground terms.
\end{proof}

\begin{corollary}\label{cor:general}
For every finite ranked alphabet $\Sigma$ and every observer $h$ onto a
two-element $\Sigma$-algebra $\A$, the following are equivalent: (i) all
operations of $\A$ are affine; (ii) typed representatives are polynomial
in $\nrm G$ and $\theta(G)$; (iii) $\B_h$ has characteristic samples of
total size polynomial in $\nrm G$ and $\theta(G)$ for every member of
$\C_h^{\mathrm{reg}}$ and every presentation $G$; (iv) some set-driven
operator has such characteristic samples.
\end{corollary}
\begin{proof}
As for Corollary~\ref{cor:dichotomy}, with Theorem~\ref{thm:general} in
place of Theorem~\ref{thm:dichotomy}.
\end{proof}

Theorem~\ref{thm:dichotomy} is the case $\Sigma=\{a,b,f\}$ with explicit
constants. If $h$ is not onto, only one value is realized, typed
representatives are untyped ones, and (ii)--(iv) hold whatever the
operations of $\A$ are; this is why ontoness is assumed.

\subsection{Beyond two elements: conjunctive contexts}\label{subsec:conj}

The proof of Theorem~\ref{thm:general} uses the two-element structure only
to produce a gadget that behaves like a conjunction. We now state the
property directly for an arbitrary finite algebra. Let $B=h(\T)$ be the set
of realized values. A \emph{$2$-context} is a term over
$\Sigma\cup\{x,y\}$ in which $x$ and $y$ occur exactly once; it induces a
map $h_\Gamma:B^2\to B$ with $h(\Gamma[u,v])=h_\Gamma(h(u),h(v))$.

\begin{definition}\label{def:conj}
A \emph{conjunctive context} for $h$ is a pair $(\Gamma,R)$ of a 2-context
$\Gamma$ and a set $R$ with $\emptyset\ne R\subsetneq B$ such that, for all
$p,p'\in B$, $h_\Gamma(p,p')\in R$ iff $p\in R$ and $p'\in R$. More
generally, a \emph{conjunctive context relative to} a set $S\subseteq B$ is
a pair $(\Gamma,R)$ with $\emptyset\ne R\subsetneq S$ and
$h_\Gamma(S\times S)\subseteq S$ such that the equivalence holds for all
$p,p'\in S$. It is \emph{rooted} if the two holes of $\Gamma$ lie in
different children of its root.
\end{definition}

\begin{theorem}\label{thm:conj}
If $h$ admits a conjunctive context, or a rooted conjunctive context
relative to some $S\subseteq B$, then there is a constant $c$ and, for
every $n\ge1$, an RTG $G_n$ with at most $cn+c$ rules and
$\theta(G_n)\le c(n+1)$ such that $L(G_n)\in\C_h^{\mathrm{reg}}$,
$\tau(G_n,h)\ge2^n$, and every characteristic sample of $L(G_n)$ for every
set-driven operator with characteristic samples throughout
$\C_h^{\mathrm{reg}}$, and every locking sequence of $L(G_n)$ for every
learner that TxtEx-identifies $\C_h^{\mathrm{reg}}$, contains a tree with
at least $2^n$ nodes.
\end{theorem}
\begin{proof}
\emph{Splitting at the root.} Let $\sigma$ be the lowest common ancestor of
the two holes of $\Gamma$, let $c$ be the 1-context obtained by replacing
the subterm $\Gamma_\sigma$ at $\sigma$ by $\hole$ (so $c=\hole$ if
$\sigma$ is the root), and let $g$ be the root symbol of $\Gamma_\sigma$, with
$x$ in its $i$-th and $y$ in its $j$-th child, $i\ne j$. Put
$\Delta(u,v)=\Gamma_\sigma[c[u],c[v]]$ and $R'=\{p\in B:h_c(p)\in R\}$.
Since $\Gamma[w,z]=c[\Gamma_\sigma[w,z]]$,
\[
h(\Delta(u,v))\in R'\iff h(\Gamma[c[u],c[v]])\in R\iff
h(c[u]),h(c[v])\in R\iff h(u),h(v)\in R'.
\]
Moreover $R'\ne\emptyset$ (for $h(u)\in R$, $h(\Gamma[u,u])\in R$, so
$h(\Gamma_\sigma[u,u])\in R'$) and $R'\ne B$ (likewise with
$h(u)\notin R$). So $(\Delta,R')$ is a rooted conjunctive context. For a rooted context
relative to $S$ we skip this step and put $\Delta=\Gamma$, $R'=R$; below,
values are then taken in $S$ (with $S=B$ in the absolute case).

\emph{Gadgets.} Fix ground terms $\rho,\kappa$ with $h(\rho)\in R'$ and
$h(\kappa)\in S\setminus R'$, and put $\Gamma^*(u,v)=\Delta(u,v)$ and
$\Pi(u)=\Delta(\rho,\Delta(u,\kappa))$. Then $h(\Gamma^*(u,v))\in R'$ iff
$h(u),h(v)\in R'$, and $h(\Pi(u))\notin R'$ because
$h(\Delta(u,\kappa))\notin R'$, provided $h(u),h(v)\in S$; since $S$ is
closed under $\Delta$, all trees built below from $\rho$, $\kappa$ by
$\Gamma^*$ and $\Pi$ have values in $S$. Let $\beta_0=\rho$ and
$\beta_{m+1}=\Gamma^*(\beta_m,\beta_m)$; the height increases with $m$.
Fix $J$ such that $\beta_J$ is taller than every ground subterm of
$\Gamma^*(\hole,\hole)$ and $\Pi(\hole)$.

\emph{The grammar.} Treat $A_1,\dots,A_n$ as variables and put $A_0=\beta_J$.
For $1\le m\le n$ let $T^\Gamma_m=\Gamma^*(A_{m-1},A_{m-1})$ and
$T^\Pi_m=\Pi(A_{m-1})$, terms over $\Sigma\cup\{A_1,\dots,A_{n-1}\}$. Let
$Q$ be the set of subterms of these $2n$ templates and of $\beta_J$, except
the variables and the templates themselves. $G_n$ has a nonterminal $K_s$ for
each $s\in Q$ with the single rule $K_s\to g'(\hat s_1,\dots,\hat s_l)$ for
$s=g'(s_1,\dots,s_l)$, where $\hat t=A_m$ if $t$ is the variable $A_m$,
$\hat t=A_0:=K_{\beta_J}$ if $t=\beta_J$, and $\hat t=K_t$ otherwise; and
the two rules of $A_m$ obtained in the same way from the roots of
$T^\Gamma_m$ and $T^\Pi_m$. The start symbol is $A_n$. By induction,
$L(A_0)=\{\beta_J\}$ and
$L(A_m)=\{\Gamma^*(u,v),\Pi(u):u,v\in L(A_{m-1})\}$; hence the only tree of
$L(A_m)$ with value in $R'$ is $\beta_{J+m}$, of size at least $2^m$, and
$\tau(G_n,h)\ge2^n$.

\emph{Conditions (D) and (R).} The map $t\mapsto\hat t$ is injective, so
distinct elements of $Q$ give rules with distinct right-hand sides, and a
rule of $A_m$ has the right-hand side of some $K_s$ only if $s$ is a
template, which is excluded. The templates are pairwise distinct: those of
different levels contain different variables or, for $m=1$, are taller than
all other ground terms involved, and $T^\Gamma_m\ne T^\Pi_m$. This gives
(D). Only the $A_m$ have two rules, both with root symbol $g$. Their $i$-th
arguments come from $c_i[c[A_{m-1}]]$ and $c_i[c[\rho]]$, where $c_i$ is
the context of $x$ inside the $i$-th child of $\Gamma_\sigma$; these
differ, because $A_{m-1}\ne\rho$ (for $m=1$, $\beta_J$ is taller than
$\rho$). Their $j$-th arguments come from $c_j[c[A_{m-1}]]$ and
$c_j[c[\Delta(A_{m-1},\kappa)]]$, which differ in size. This gives (R).

\emph{Conclusion.} By Lemma~\ref{lem:role}, $L=L(G_n)$ is substitutable;
$L^-=L\cap h^{-1}(B\setminus R')=L\setminus\{\beta_{J+n}\}$ is in
$\C_h^{\mathrm{reg}}$ by Lemma~\ref{lem:subst}(2); and the proof of
Theorem~\ref{thm:C} applies to $(L,L^-)$. Each level contributes at most
$\size{T^\Gamma_m}+\size{T^\Pi_m}$ rules, a constant. The tree
$\Pi^m(\beta_J)\in L(A_m)$ has size linear in $m$, and every nonterminal of
level $m$ derives a tree built from at most two trees of $L(A_{m-1})$ and a
constant number of further nodes; hence $\theta(G_n)=O(n)$.
\end{proof}

\begin{corollary}\label{cor:conj}
(1) A two-element observer onto its carrier admits a conjunctive context iff
some operation is not affine. (2) If a binary symbol $f$ acts on $B$ as a
semilattice operation and $\size B\ge2$, then $(f(x,y),\{m\})$ is a
conjunctive context for every maximal element $m$ of $B$ in the order
$p\le p'\iff f^{\A}(p,p')=p$. (3) For every observer that either is a linear group observer or
admits a conjunctive context, typed representatives are polynomial iff
characteristic data are polynomial for some set-driven operator, iff they
are polynomial for $\B_h$.
\end{corollary}
\begin{proof}
(1) If some operation is not affine, the branching gadget $\Gamma$ in the
proof of Theorem~\ref{thm:general} with $R=\{r\}$ is a conjunctive
context. Conversely, a conjunctive context gives $\tau(G_n,h)\ge2^n$ with
$\nrm{G_n}$ and $\theta(G_n)$ linear, contradicting Theorem~\ref{thm:D}(1)
for affine observers. (2) If $f^{\A}(p,p')=m$ then $m\le p$ and $m\le p'$, so
$p=p'=m$ by maximality; and $f^{\A}(m,m)=m$.
(3) For linear group observers all three hold by Theorem~\ref{thm:A} and
Corollary~\ref{cor:linear}; with a conjunctive context all three fail by
Theorem~\ref{thm:conj}.
\end{proof}

For instance, let $\Sigma=\{a,b,c,f\}$ with $a,b,c\mapsto0,1,2$. If
$f^{\A}$ is multiplication modulo $3$, then $f(x,y)$ with $R=\{1,2\}$ is a
conjunctive context. If $f^{\A}=\min$ on the chain $0<1<2$, then both
$R=\{2\}$ and $R=\{1,2\}$ work.

\subsection{Deciding the criteria, and three-element algebras}
\label{subsec:three}

All criteria above can be checked mechanically. Let the
\emph{translations} of $h$ be the maps $B\to B$ induced by 1-contexts; they
form a finite monoid, generated by the maps
$p\mapsto g^{\A}(c_1,\dots,p,\dots,c_k)$ with constants from $B$.

\begin{proposition}\label{prop:decide}
(1) Every 2-context factors as
$c[g(\dots,c_i[x],\dots,c_j[y],\dots)]$ with 1-contexts $c,c_i,c_j$ and
ground trees at the other positions, so its map is
$u\circ g^{\A}(\dots,v_1(x),\dots,v_2(y),\dots)$ with translations
$u,v_1,v_2$. Hence the existence of a conjunctive context (absolute, or
rooted relative to some $S$) is decidable.
(2) $\kappa_D(h)$ is computable.
(3) The existence of a cost ranking is decidable.
\end{proposition}
\begin{proof}
(1) Factor at the lowest common ancestor of the holes. (3) There are finitely
many maps $B\to\{0,\dots,\size B-1\}$, and the condition only compares ranks.
(2) For a configuration restricted to a subtree containing at least one hole,
record the pair $(b,S)$ of its value when no hole is switched and the set of
its values under nonempty switches. The pair of a node is determined by the
operation, the constant children and the pairs of the hole-containing
children; a configuration is fully sensitive iff $b\notin S$ at the root,
and then also at every hole-containing node. If the number of holes of fully
sensitive configurations is unbounded, some configuration has a root-to-hole
path with more than $\size B2^{\size B}$ branching nodes, two of which carry
the same pair; repeating the segment between them gives arbitrarily many
holes. So $\kappa_D=\infty$ iff a fully sensitive configuration with more
than $r^{\size B2^{\size B}}$ holes exists, which a fixpoint computation over
the finitely many pairs decides.
\end{proof}

Most exponential observers already have a conjunctive context on a
two-element set, and these can be found fast. A conjunctive context of a
quotient $\A/\vartheta$, relative to $S$ with $R$, is one of $\A$ relative
to the preimages of $S$ and $R$; when every element is the value of a
constant, one of a subalgebra is one of $\A$.

\begin{proposition}\label{prop:twoelt}
For fixed $\Sigma$, whether $h$ admits a conjunctive context relative to a
two-element set can be decided in time polynomial in $q$.
\end{proposition}
\begin{proof}
By Proposition~\ref{prop:decide}(1) the map of a 2-context is
$u\circ g^{\A}(\dots,v_1(x),\dots,v_2(y),\dots)$ with translations
$u,v_1,v_2$ and constants at the other positions. For $S=\{p,p'\}$ and
$R=\{p\}$ we need $\Gamma(p,p)=p$ and $\Gamma(p,p')=\Gamma(p',p)=
\Gamma(p',p')=p'$. Only the pairs $(v_i(p),v_i(p'))$ matter, and they range
over the set of pairs reachable from $(p,p')$ by applying the same basic
translation to both coordinates, since the translations are the compositions
of basic translations; a search over at most $q^2$ pairs finds them. For
each choice of the two pairs and of the constants, the four values
$a,b_1,b_2,b_3$ of $g^{\A}(\dots)$ at $(p,p),(p,p'),(p',p),(p',p')$ are
determined, and a suitable $u$ exists iff $(p,p',p',p')$ is reachable from
$(a,b_1,b_2,b_3)$ in the same way, a search over at most $q^4$ tuples.
\end{proof}

On $\Sigma_3$, $18582$ of the $18606$ exponential observers have a
conjunctive context on a two-element set; the other $24$ need $S=B$.

We applied these procedures to the smallest family beyond two elements:
the signature $\Sigma_3=\{c_0,c_1,c_2,f\}$ with $h(c_i)=i$ and $f$ binary,
that is, to all $3^9=19683$ operations $f$ on $\{0,1,2\}$.

\begin{theorem}[computer-assisted]\label{prop:three}
Every observer on $\Sigma_3$ falls under exactly one of the following.
\begin{enumerate}
\item It admits a conjunctive context, absolute (18582 observers) or only
relative to a proper subset (24 observers). Then typed representatives
and, for every learner, characteristic data are exponential
(Theorem~\ref{thm:conj}).
\item It satisfies one of the criteria of Section~\ref{subsec:criteria}:
$\kappa_D\le3$ (837 observers), a cost ranking (12 further ones), layered
cancellation (12 further ones), or the congruence criterion with a
two-element affine quotient and $\kappa_\vartheta=2$ (the remaining 216).
Then typed representatives and characteristic data for $\B_h$ are
polynomial (with Theorem~\ref{thm:charsample}).
\end{enumerate}
In total 18606 observers are exponential and 1077 polynomial. In particular, on
$\Sigma_3$ typed representatives are polynomial iff characteristic data are
polynomial for some set-driven operator iff there is no conjunctive
context, absolute or relative. Moreover, the 1077 polynomial observers are
exactly the solvable ones, so on $\Sigma_3$ property $\mathrm P$, sequential
solvability and solvability coincide, and Corollary~\ref{cor:solvable}
gives a uniform proof of the polynomial cases.
\end{theorem}

The computation is exact (finite monoids and finite abstract states); the
scripts are listed in the appendix. No observer received both an exponential
and a polynomial certificate. Item~1 needed relative contexts. For
the operation $f_1$ below there is no absolute conjunctive context, but
$f_1$ is $\land$ on the subset $\{0,1\}$, which a grammar can enforce by
using only the constants $c_0,c_1$; a random search over layered grammars
had first found this family. The operation $f_2$, with identity $0$,
$f_2(1,1)=f_2(2,2)=0$ and $f_2(1,2)=f_2(2,1)=1$, needs the congruence
criterion: $\kappa_D=\infty$ because of combs $f_2(x_1,f_2(x_2,\dots))$ with
bases $0$ and alternatives $1$, but the partition $\{0,2\}\mid\{1\}$ is a
congruence with quotient $\oplus$, and switches inside $\{0,2\}$ cancel in
pairs:
\[
\begin{array}{c|ccc}
f_1&0&1&2\\\hline
0&0&0&2\\
1&0&1&2\\
2&2&2&1
\end{array}
\qquad\qquad
\begin{array}{c|ccc}
f_2&0&1&2\\\hline
0&0&1&2\\
1&1&0&1\\
2&2&1&0
\end{array}
\]

\subsection{Semigroup observers}\label{subsec:semigroups}

For one family of observers of every size the two sides meet. Let $S$ be a
finite semigroup, $\Sigma_S=\{c_s:s\in S\}\cup\{f\}$ with $c_s$ nullary and
$f$ binary, and $h_S$ the observer with $h_S(c_s)=s$ and $f^{\A}$ the
multiplication. By associativity the value of a tree is the product of its
leaf labels from left to right, and a linear polynomial is a map
$(x_1,\dots,x_n)\mapsto u_0x_1u_1\cdots x_nu_n$ with $u_j\in S^1$, up to the
order of the variables. Let $K$ be the minimal ideal of $S$. We use two
standard facts \cite{Howie1995}: $K$ is completely simple, and by Rees's
theorem it is isomorphic to a Rees matrix semigroup $M[\mathbb G;I,\Lambda;P]$,
with elements $(i,g,\lambda)$ and product
$(i,g,\lambda)(j,g',\mu)=(i,g\,p_{\lambda j}\,g',\mu)$ for a group
$\mathbb G$ and a matrix $P=(p_{\lambda j})$ over $\mathbb G$.

\begin{lemma}\label{lem:translations}
For $s\in S$ there are maps $\sigma_s:I\to I$, $\phi_s:I\to\mathbb G$,
$\tau_s:\Lambda\to\Lambda$, $\psi_s:\Lambda\to\mathbb G$ with
$s(i,g,\lambda)=(\sigma_s(i),\phi_s(i)g,\lambda)$ and
$(i,g,\lambda)s=(i,g\psi_s(\lambda),\tau_s(\lambda))$.
\end{lemma}
\begin{proof}
Fix $j\in I$ and $\lambda_0\in\Lambda$. Then
$(i,g,\lambda)=(i,p_{\lambda_0j}^{-1},\lambda_0)(j,g,\lambda)$, and
$s(i,p_{\lambda_0j}^{-1},\lambda_0)\in K$ depends only on $s$ and $i$; write it
$(i',g'',\lambda')$. So $s(i,g,\lambda)=(i',g''p_{\lambda'j}g,\lambda)$. The
right translations are symmetric.
\end{proof}

\begin{theorem}[Semigroup observers]\label{thm:semigroups}
For a finite semigroup $S$ the following are equivalent.
\begin{enumerate}
\item $h_S$ has property $\mathrm P$.
\item $h_S$ is sequentially solvable.
\item $h_S$ admits no conjunctive context, neither absolute nor rooted
relative to a subset.
\item Every idempotent of $S$ lies in its minimal ideal $K$.
\item $eSe$ is a group for every idempotent $e$ ($S$ is a local group).
\end{enumerate}
Hence for semigroup observers typed representatives are polynomial iff
characteristic data are polynomial for $\B_h$ iff characteristic data are
polynomial for some set-driven operator, and otherwise every learner needs
exponentially large data on compact thin targets.
\end{theorem}
\begin{proof}
(2)$\Rightarrow$(1) is Corollary~\ref{cor:solvable}. (1)$\Rightarrow$(3):
a conjunctive context gives $\tau(G_n,h_S)\ge2^n$ with $\nrm{G_n}$ and
$\theta(G_n)$ linear (Theorem~\ref{thm:conj}), which property $\mathrm P$
excludes.

(3)$\Rightarrow$(4). Let $e\notin K$ be idempotent, take $k\in K$ and let
$e'$ be the idempotent power of $eke$. Then $e'\in K$, so $e'\ne e$, and
$ee'=e'e=e'$ because $e\,eke=eke=eke\,e$. The set $\{e,e'\}$ is closed under
multiplication, and $(f(x,y),\{e\})$ is a rooted conjunctive context relative
to it: $pq=e$ iff $p=q=e$ for $p,q\in\{e,e'\}$.

(4)$\Leftrightarrow$(5). If $e\in K$ then $eSe\subseteq K$ and
$eSe=eKe$, which is the maximal subgroup of $K$ at $e$ (in coordinates,
$\{i\}\times\mathbb G\times\{\lambda\}$ for $e=(i,p_{\lambda i}^{-1},\lambda)$).
If $e\notin K$, then $eSe$ contains the two idempotents $e$ and $e'$ above,
so it is not a group.

(4)$\Rightarrow$(2). First, $S^{m}\subseteq K$ for $m=\size S+1$, where $S^j$
is the set of products of $j$ elements: if $s_1\cdots s_m\notin K$, two of
the prefixes $s_1\cdots s_a$, $s_1\cdots s_b$ with $a<b$ are equal, so with
$u=s_{a+1}\cdots s_b$ and $u^\omega$ its idempotent power,
$s_1\cdots s_a=s_1\cdots s_au^\omega\in K$ by (4), and then
$s_1\cdots s_m\in K$ since $K$ is an ideal, a contradiction. The sets
$I_j=K\cup S^j$ are ideals with $I_1=S$ and $I_m=K$. Consider the chain
\[
0_S\subseteq\vartheta_H\subseteq\rho_{I_m}\subseteq\rho_{I_{m-1}}\subseteq
\dots\subseteq\rho_{I_1}=1_S,
\]
where $\rho_I$ is the Rees congruence of an ideal $I$ (one class $I$, all
other classes singletons) and $\vartheta_H$ relates two elements iff they are
equal or both lie in $K$ with the same coordinates $i$ and $\lambda$. By
Lemma~\ref{lem:translations} and the product rule, $\vartheta_H$ is a
congruence. We show that every factor is sequentially abelian.

\emph{$\vartheta_H$.} Fix a linear polynomial
$\pi=u_0x_1u_1\cdots x_nu_n$, numbered from left to right, and classes
$K_1,\dots,K_n$. Variables in singleton classes are constants. If some
$K_l$ lies in $K$, evaluate the product from left to right: by the product
rule and Lemma~\ref{lem:translations} the running product is either a fixed
element outside $K$ or an element $(i,w,\lambda)$ of $K$ whose coordinates
$i,\lambda$ depend only on the classes, and $w$ is a product in $\mathbb G$
of the $\mathbb G$-coordinates of the variables in $K$, in their order, and
of elements of $\mathbb G$ that depend only on the classes. So
$\pi(\vec x,\vec y,\vec z)$ has fixed outer coordinates and middle
coordinate $L(\vec x)M(\vec y)R(\vec z)$, and cancellation in $\mathbb G$
gives the condition, as in the proof of Lemma~\ref{lem:groupword}.

\emph{$\rho_K/\vartheta_H$.} In $S/\vartheta_H$ the image of $K$ is the
rectangular band $I\times\Lambda$ with $(i,\lambda)(j,\mu)=(i,\mu)$, and
$s(i,\lambda)=(\sigma_s(i),\lambda)$, $(i,\lambda)s=(i,\tau_s(\lambda))$. The
congruence collapses $I\times\Lambda$; the other classes are singletons. If
$\pi$ has a variable in the collapsed class, the coordinate $i$ of its value
is $\sigma_u(i_0)$, where $i_0$ comes from the leftmost factor in
$I\times\Lambda$ (a variable of the collapsed class or a constant, at a
position fixed by the classes) and $u$ is the product of the factors before
it, which are singletons; symmetrically for $\lambda$. Let
$\pi(\vec a,\vec c)=\pi(\vec a,\vec d)$ with $\vec a,\vec b$ and $\vec c,\vec d$
in the same classes. If that leftmost factor belongs to $\vec x$ or is a
constant, the coordinate $i$ of $\pi(\vec b,\vec c)$ and $\pi(\vec b,\vec d)$
is the same; if it belongs to $\vec y$, the factors before it do not change
when $\vec a$ is replaced by $\vec b$, and the hypothesis gives equality.
The same holds for $\lambda$, so the factor is abelian in any order.

\emph{$\rho_{I_j}/\rho_{I_{j+1}}$.} In $S/\rho_{I_{j+1}}$ the class $I_{j+1}$
is a zero $z$, and $I_jS\cup SI_j\subseteq I_{j+1}$. A linear polynomial
with a variable in the collapsed class $I_j$ and at least one further
factor is constant $z$ on the classes; with no further factor it is a
projection. Either way the term condition holds, in any order.
\end{proof}

Local groups also mark the polynomial boundary for strings in the companion
paper \cite{KuriyamaTCS1}, there at the level of pseudovarieties; for trees
with an associative operation the boundary holds for each individual
semigroup. The proof of (3)$\Rightarrow$(4) shows that for semigroups the
only obstruction is a two-element semilattice $\{e,e'\}$ inside $S$. Completely
simple semigroups that are not rectangular groups, such as
$M[\mathbb Z_2;2,2;P]$ with $p_{22}\ne1$ and the other entries $1$, are
polynomial although their idempotents do not form a subsemigroup. The
layer $\vartheta_H$ is abelian when $\mathbb G$ is abelian; for non-abelian
$\mathbb G$ it is only sequentially abelian, as for groups.

\subsection{Commutative idempotent observers}\label{subsec:ci}

A second family in which the two sides seem to meet consists of
\emph{commutative idempotent} observers: one binary operation with
$x\cdot y=y\cdot x$ and $x\cdot x=x$, and all constants. Idempotent
commutative quasigroups (such as $x\cdot y=-x-y$ on $\mathbb Z_3$, or
$x\cdot y=(x+y)/2$ on $\mathbb Z_q$ for odd $q$) have property $\mathrm P$
by Theorem~\ref{thm:cancellative}.

\begin{proposition}[computer-assisted]\label{prop:ci}
A commutative idempotent observer on at most four elements has property
$\mathrm P$ iff it is a quasigroup, and otherwise admits a conjunctive
context. On three elements the only polynomial one is $x\cdot y=-x-y$; on
four elements none of the $4096$ is polynomial: $4088$ have a conjunctive
context on a two-element set, and the other $8$ have a congruence with a
three-element class whose quotient is the two-element semilattice.
\end{proposition}

Random samples point the same way: all $3000$ sampled commutative
idempotent operations on five elements and all $1000$ on six (none of them a
quasigroup)
admit a conjunctive context on a two-element set, as do $20$ random
nine-element extensions of $x\cdot y=-x-y$ on $\mathbb Z_3$ by itself (with
random fibre operations between different classes; none is a quasigroup),
for which also $\kappa_\vartheta=\infty$ for the projection kernel. We conjecture that a finite commutative idempotent observer has
property $\mathrm P$ iff it is a quasigroup.

\section{Related work and limitations}

\paragraph{Known ingredients.}
The operator $\B_h$ is the typed form of the substitutable-language learner
\cite{ClarkEyraud2007}; its soundness and the characteristic set with one example per nonterminal
and per rule are the specializations of
\cite[Theorem~1, Lemma~3]{Yoshinaka2015} to regular tree grammars with a
typing, and tree-substitutable learning appears for simple context-free tree
grammars in \cite{KasprzikYoshinaka2011}. Distributional learning of
nonlinear tree grammars \cite{CKKY2016} is outside our scope. Other
positive-data learners for subclasses of regular tree languages include
reversible tree languages \cite{LopezSempereGarcia2004} and the classes of
\cite{Fernau2007}; with membership queries the whole class is learnable
\cite{BesombesMarion2007}. We have not compared their characteristic data
with ours. The path
bound in Theorem~\ref{thm:A} is the usual pumping argument for products of
tree grammars with finite algebras; the zero-sum step is a standard use of
the Davenport constant. We have not found prior work bounding typed
representatives of regular tree grammars by zero-product arguments, but our
search was limited, and we make no priority claim for
Theorems~\ref{thm:A}, \ref{thm:D}, \ref{thm:C}, \ref{thm:C2}
\ref{thm:dichotomy}, \ref{thm:general}, \ref{thm:conj} or~\ref{thm:cancel}; Lemma~\ref{lem:role} is
essentially known (Remark~\ref{rem:reversible}).

\paragraph{What is new here, as far as we can tell.}
(a) The extension of the zero-sum argument to non-abelian groups with linear
word operations through the conjugation formula of Lemma~\ref{lem:conj}.
(b) The dichotomy for two-element observers, at the level of
representatives and at the level of characteristic data for every learner
(Corollary~\ref{cor:general}).
(c) The notion of a conjunctive context and the resulting lower bound for
arbitrary finite observers (Theorem~\ref{thm:conj}).
(d) Learner-independent exponential lower bounds from compact grammars of
small thickness whose languages are substitutable outright (zero-reversible
in the sense of Remark~\ref{rem:reversible}); in particular for a two-element semilattice observer with
one identity-valued leaf, contrasted with the affine observer on the same
carrier and signature.
(e) Upper-bound criteria beyond groups (cancellation numbers, cost rankings,
layered cancellation, congruences), the theorem that sequentially abelian
congruences preserve polynomial bounds, so that solvable observers, groups
and their iterated extensions are polynomial (Theorem~\ref{thm:abelian},
Lemma~\ref{lem:groupword}, Corollary~\ref{cor:solvable}), the analogous
statement for cancellative layers, which covers all quasigroups
(Theorem~\ref{thm:cancellative}, Corollary~\ref{cor:mixed}), and a complete
computer-assisted classification of the three-element observers with one
binary operation and all constants (Theorem~\ref{prop:three}), where
polynomial observers are exactly the solvable ones; and the classification
of semigroup observers of every size by local groups
(Theorem~\ref{thm:semigroups}).

\paragraph{Limitations.}
Only regular tree grammars without unit rules and with one start symbol are
treated. Sizes are expanded node counts. The upper bounds are polynomial for
fixed $\Sigma$ and $h$; uniformly in $r$ and $q$ the factor $q^r$ in $P'$ is
exponential. The lower bound concerns total data size, not sample
cardinality or computation time. The dichotomies are proved for
two-element observers; for larger algebras we have sufficient conditions on both sides, which
decide all three-element observers with one binary operation and all
constants. Solvability is sufficient but not necessary for property
$\mathrm P$ (the group $A_5$, and quasigroups on four elements); chains of
sequentially abelian and cancellative layers are sufficient, and we do not
know whether they are necessary. Beyond three elements, the
classification is complete only for semigroup observers.

\section{Open problems}

\begin{problem}\label{prob:data}
Does every finite observer without property $\mathrm P$ admit a conjunctive
context, absolute or rooted relative to a subset? A positive answer,
together with Theorem~\ref{thm:conj} and the upper bound of
Theorem~\ref{thm:charsample}, would give for every finite observer: typed
representatives are polynomial iff characteristic data are polynomial iff
there is no such context. This holds for two elements
(Corollary~\ref{cor:conj}(1)) and for three elements with one binary
operation and all constants (Theorem~\ref{prop:three}). A proof in general
would need an upper-bound argument that covers all observers without a
conjunctive context, for instance by iterating the congruence criterion.
On three elements, and on all four-element samples of
Appendix~(xvi), the observers without a conjunctive context are exactly the
solvable ones. The group $A_5$ and the non-solvable quasigroups on four
elements show that in general they are not; both are covered by
Corollary~\ref{cor:mixed}. Does every finite observer without a conjunctive
context have a chain of congruences whose factors are sequentially abelian
or cancellative? Together with Corollary~\ref{cor:mixed} and
Theorem~\ref{thm:conj}, a positive answer would give: polynomial iff such a
chain exists iff there is no conjunctive context.
Theorem~\ref{thm:semigroups} gives this for all semigroup observers, and
Theorem~\ref{thm:cancellative} for all observers with injective
translations, which have no conjunctive context and property $\mathrm P$. A test case is the class of commutative idempotent observers
(Section~\ref{subsec:ci}), where we conjecture that property $\mathrm P$
holds exactly for quasigroups.
\end{problem}

\begin{problem}
Classify finite algebras with property $\mathrm P$. For group carriers,
are operations with repeated variables (e.g.\ commutators in
non-nilpotent groups) of type $\mathrm E$? Is $\kappa-1$ the right factor in
Theorem~\ref{thm:A}, and can $\size{\mathbb G}$ be replaced by an ordered Davenport
constant for non-abelian $\mathbb G$?
\end{problem}

\begin{problem}
Transfer the results to Yoshinaka's $\Sigma$-grammars. The proof of
Theorem~\ref{thm:A} uses independent children, additivity of expanded size,
one-hole context transport and the absence of copying; each must be
re-examined for multi-sorted and nonlinear operations.
\end{problem}

\appendix
\section{Computational checks}
The following were checked by exact integer computation (scripts and logs
in \nolinkurl{research/round1/tools} and \nolinkurl{research/round1/results}). They support, but
do not replace, the proofs. (i) The typed least-size solver agrees with
brute-force enumeration on 756 typed pairs of random grammars. (ii)
Proposition~\ref{prop:andxor} for $0\le n\le12$. (iii) Theorem~\ref{thm:A}
on about 1500 random grammars over $\mathbb Z_2$, $\mathbb Z_3$,
$\mathbb Z_4$, $\mathbb Z_2^2$, $\mathbb Z_5$, $\mathbb Z_6$ and $S_3$ (with
all endomorphisms and anti-endomorphisms), with no violation. (iv) The
families of Theorem~\ref{thm:D}(2) for all eight non-affine binary
operations, $1\le n\le10$. (v) Lemmas~\ref{lem:family}
and~\ref{lem:subst} for $n\le3$ by enumerating all subtrees and contexts of
the finite languages. (vi) $L(\B_h(K(G,h)))=L$ for $L_n,L_n^-$ ($n\le3$,
also for random supersets of $K$) and, by an exact subset construction, for
twelve infinite languages $h^{-1}(F)$ over affine observers. (vii)
Proposition~\ref{prop:tight} for all coprime $2\le q\le7$, $1\le m\le8$.
(viii) The failures in Remark~\ref{rem:g} by enumeration ($n\le3$ for (i);
for (ii) the stated witnesses were also checked by hand). (ix)
Lemmas~\ref{lem:marker-grammar} and~\ref{lem:marker-subst} for $n\le4$
by enumerating all subtrees and contexts ($\size{M_4}=1806$), the
reconstruction of $M_n$ and $M_n^-$ by $\B_{h_\land}$, and the values of
$\theta$ and $\tau$ for $n\le12$. (x) Lemma~\ref{lem:role} on 723 random
acyclic grammars satisfying (D) and (R), all of whose languages were
substitutable. (xi) For all eight non-affine operations, the families of
Theorem~\ref{thm:dichotomy} (built through the symmetries $\pi,\mu$):
conditions (D) and (R), substitutability of $L(G_n)$ and of the filtered
language for $n\le4$, uniqueness and size of the rare tree, and $\theta$
for $n\le10$. (xii) The construction of Theorem~\ref{thm:general} on four
hand-picked signatures (a ternary majority with negation; a single leaf with
a constant unary operation and $\mathrm{NAND}$; $\lor$ with negation; a
ternary $x\land\lnot y\oplus z$) for $n\le3$, and on 230 random onto,
non-affine two-element algebras over random signatures (arities up to $3$)
for $n\le2$: conditions (D) and (R), uniqueness of the rare tree,
substitutability, linear growth of $\theta$ and doubling of $\tau$.
(xiii) The construction of Theorem~\ref{thm:conj} on five hand-picked
three-element examples (multiplication modulo $3$, a chain with $\min$ with
two choices of $R$, a context $g(f(x,y))$ whose holes split below the root,
and a ternary operation with a constant argument) and on $105$ random
three-element algebras for which a conjunctive context was found among eight
small candidate contexts, for $n\le2$ (and the hand-picked ones up to
$\theta,\tau$ for $n\le6$). All finite languages were enumerated up to their
exact maximal tree size. (xiv) Proposition~\ref{prop:three}: exact
computation over all $3^9$ tables (translation monoids, the pair abstraction
for $\kappa_D$, rankings); the $24$ relative cases were also run through the
full construction of Theorem~\ref{thm:conj} for $n\le2$ (and the doubling of
the least $R$-valued tree for $n\le6$). As a consistency check, no table was
certified both exponential and polynomial. (xv) The layered and congruence
criteria on the $228$ observers left open by the first two criteria: all of
them are certified, and a randomized search for exponential layered
families (up to four nonterminals per level, $4000$ tries per class) found
none among them. (xvi) Solvability (scripts in
\nolinkurl{research/round2/tools}): the term condition $C(\vartheta,\vartheta;0)$
was computed from its definition, as the subalgebra of $\A^{2\times2}$
generated by the matrices $\bigl(\begin{smallmatrix}a&a\\b&b\end{smallmatrix}\bigr)$
and $\bigl(\begin{smallmatrix}c&d\\c&d\end{smallmatrix}\bigr)$ with
$a\mathrel\vartheta b$, $c\mathrel\vartheta d$, and agreed with a second
implementation (the congruence $\Delta_{\vartheta,\vartheta}$) on all $23508$
congruences of three-element tables and on $3046$ congruences of
four-element tables; for the $117$ abelian three-element algebras it was also
confirmed directly on all ternary polynomials (one $x$- and two $y$-variables). Over $\Sigma_3$ exactly the
$1077$ polynomial observers are solvable, and every abelian congruence has
$\kappa_\vartheta$ at most its largest class size (2142 cases), as
Theorem~\ref{thm:abelian} predicts. On four elements with one binary
operation and all constants, the classifier (conjunctive contexts and the
criteria of Section~\ref{subsec:criteria}) certified every one of $1000$
random tables, $3600$ random tables compatible with the partition
$\{0,1\}\mid\{2,3\}$ with affine quotient, and $2000$ random tables
compatible with $\{0,1\}\mid\{2\}\mid\{3\}$ with solvable quotient: in all
cases polynomial iff solvable. A random sample of $2400$ of the $32768$
split extensions of $\mathbb Z_2$ by $\mathbb Z_2$ (affine quotient,
coefficients depending on the quotient values) were all certified
polynomial, and all $288$ one-entry perturbations of six polynomial
four-element tables (affine over $\mathbb Z_4$ or $\mathbb Z_2^2$, and two
twisted ones) admit a relative conjunctive context.
(xvii) Theorem~\ref{thm:abelian} for group-word layers (scripts in
\nolinkurl{research/round3/tools}): $200$ random group-word extensions of an
affine operation on $\mathbb Z_2$ by $S_3$ (constants, argument order and
endomorphisms or anti-endomorphisms chosen independently for each pair of
quotient values), with the exact pair abstraction for $\kappa_\vartheta$:
always $\kappa_\vartheta\le4\le\size{S_3}$, while the kernel was abelian
in only $4$ of them. (xviii) Theorem~\ref{thm:semigroups} (scripts in
\nolinkurl{research/round4/tools}): all labeled semigroups of order at most
$4$ ($1$, $8$, $113$ and $3492$ tables, enumerated by backtracking) were
classified by the general classifier, which found a conjunctive context or
a polynomial certificate for each; property $\mathrm P$ held exactly when
all idempotents lie in the minimal ideal, and exactly when every $eSe$ is a
group ($1+6+38+556$ polynomial). The classifier also certified the
completely simple semigroups $M[\mathbb Z_2;2,2;P]$ for both normalized
matrices $P$, and $M[\mathbb Z_2;1,2;P]$ with $p_{21}\ne1$, as polynomial.
(xix) Theorem~\ref{thm:cancellative} for quasigroups (scripts in
\nolinkurl{research/round5/tools}): exact $\kappa_D$ for all $576$ Latin
squares of order $4$ (values $3$ and $4$; bound $5$), and for random Latin
squares from the Jacobson--Matthews chain: $40$ of order $5$ (all $5$;
bound $9$), $60$ of order $6$ ($6$ or $7$; bound $17$) and $40$ of order $7$
($7$ or $9$; bound $33$). So $\kappa_D$ can exceed $q$, unlike the group
case; in these samples it did so exactly for the squares that violate the
inequality $\size{XY}\ge\size X+\size Y-1$ for some $X,Y$ whose product
has an element with a unique representation; where this inequality holds,
the proof of Theorem~\ref{thm:cancellative} gives $\size{X_v}\ge n_v+1$ for
$n_v$ holes below $v$, hence $\kappa_D\le q$ for a binary operation. Of the $576$ squares of order $4$, $384$ give
non-solvable algebras. All $384$ have no congruences besides $0_B$ and
$1_B$, and for each of them a linear polynomial
$g(t_1(g(x,y)),t_2(g(z,w)))$ with translations $t_1,t_2$ violates the
ordered term condition in all $24$ orders of its variables ($192$ of them
already with $t_1=t_2=\mathrm{id}$), so none is sequentially solvable; as
a control, for the $192$ solvable squares no such polynomial violates it.
(xx) Two-element contexts and commutative idempotent observers (scripts in
\nolinkurl{research/round6/tools}): the search of
Proposition~\ref{prop:twoelt} never fires on a polynomial observer of
$\Sigma_3$ or on a quasigroup of order $4$, and fires on $18582$ of the
$18606$ exponential observers of $\Sigma_3$. For
Proposition~\ref{prop:ci} all $27$ and $4096$ commutative idempotent tables
of orders $3$ and $4$ were classified by the classifier, and certified a
second time by the two-element search, applied to the algebra or to its
quotients. The random samples of orders $5$, $6$ and $9$ were checked with
the two-element search only, and a further $300$ random tables of order $5$
with the full classifier (all exponential); for the nine-element extensions $\kappa_\vartheta$ was computed
with the pair abstraction.

\begin{thebibliography}{99}
\bibitem{BlumBlum1975}
L.~Blum and M.~Blum.
\newblock Toward a mathematical theory of inductive inference.
\newblock {\em Information and Control}, 28(2):125--155, 1975.

\bibitem{ClarkEyraud2007}
A.~Clark and R.~Eyraud.
\newblock Polynomial identification in the limit of substitutable
context-free languages.
\newblock {\em Journal of Machine Learning Research}, 8:1725--1745, 2007.

\bibitem{BesombesMarion2007}
J.~Besombes and J.-Y. Marion.
\newblock Learning tree languages from positive examples and membership
queries.
\newblock {\em Theoretical Computer Science}, 382:183--197, 2007.

\bibitem{CKKY2016}
A.~Clark, M.~Kanazawa, G.~M. Kobele, and R.~Yoshinaka.
\newblock Distributional learning of some nonlinear tree grammars.
\newblock {\em Fundamenta Informaticae}, 2016.
\newblock doi:10.3233/FI-2016-1391.

\bibitem{Fernau2007}
H.~Fernau.
\newblock Learning tree languages from text.
\newblock {\em RAIRO -- Theoretical Informatics and Applications}, 2007.

\bibitem{FreeseMcKenzie1987}
R.~Freese and R.~McKenzie.
\newblock {\em Commutator Theory for Congruence Modular Varieties}.
\newblock London Mathematical Society Lecture Note Series 125, Cambridge
University Press, 1987.

\bibitem{GeroldingerHalterKoch2006}
A.~Geroldinger and F.~Halter-Koch.
\newblock {\em Non-Unique Factorizations: Algebraic, Combinatorial and
Analytic Theory}.
\newblock Chapman \& Hall/CRC, 2006.

\bibitem{Gold1967}
E.~M. Gold.
\newblock Language identification in the limit.
\newblock {\em Information and Control}, 10(5):447--474, 1967.

\bibitem{HobbyMcKenzie1988}
D.~Hobby and R.~McKenzie.
\newblock {\em The Structure of Finite Algebras}.
\newblock Contemporary Mathematics 76, American Mathematical Society, 1988.

\bibitem{Howie1995}
J.~M.~Howie.
\newblock {\em Fundamentals of Semigroup Theory}.
\newblock London Mathematical Society Monographs (New Series) 12, Oxford
University Press, 1995.

\bibitem{KasprzikYoshinaka2011}
A.~Kasprzik and R.~Yoshinaka.
\newblock Distributional learning of simple context-free tree grammars.
\newblock In {\em Algorithmic Learning Theory (ALT 2011)}, LNCS 6925.
\newblock Springer, 2011.
\newblock doi:10.1007/978-3-642-24412-4\_31.

\bibitem{KuriyamaTCS1}
T.~Kuriyama.
\newblock Distributional learning of context-free languages under fixed
finite-semigroup typing.
\newblock Manuscript under review.

\bibitem{KuriyamaClass}
T.~Kuriyama.
\newblock Which fixed typings give polynomial characteristic data? {A}
classification for substitutable context-free languages.
\newblock Manuscript in preparation.

\bibitem{LopezSempereGarcia2004}
D.~L\'opez, J.~M. Sempere, and P.~Garc\'ia.
\newblock Inference of reversible tree languages.
\newblock {\em IEEE Transactions on Systems, Man, and Cybernetics, Part B},
34(4):1658--1665, 2004.

\bibitem{Sakakibara1992}
Y.~Sakakibara.
\newblock Efficient learning of context-free grammars from positive
structural examples.
\newblock {\em Information and Computation}, 97(1):23--60, 1992.

\bibitem{Yoshinaka2015}
R.~Yoshinaka.
\newblock General perspective on distributionally learnable classes.
\newblock In {\em Proceedings of the 14th Meeting on the Mathematics of
Language (MoL 2015)}, pages 87--98, 2015.
\newblock doi:10.3115/v1/W15-2308.
\end{thebibliography}
\end{document}
```
# ===== results/ci4_ecert.stdout.txt =====
```
{'section': 4088, 'quotient': 8} (1s)
```
# ===== results/ci_ext2_1.stdout.txt =====
```
summary 20 {'kappa=inf/abelian=False/canc=False/chain=False': 20} (71s)
```
# ===== results/ci_ext_kappaD.stdout.txt =====
```
```
# ===== results/ci_ext_sections.stdout.txt =====
```
instances 20 with a two-element context 20
```
# ===== results/ci_survey_5.stdout.txt =====
```
n 5 N 3000 {'section': 3000} (9s)
```
# ===== results/ci_survey_6.stdout.txt =====
```
n 6 N 1000 {'section': 1000} (22s)
```
# ===== results/commidem4_all.stdout.txt =====
```
commutative idempotent, n=4, all {'E/nochain': 4096} interesting 0 (186s)
```
# ===== results/family_commidem_4_2.stdout.txt =====
```
progress 900 {'E/nochain': 900}
progress 1000 {'E/nochain': 1000}
commidem 4 1000 {'E/nochain': 1000} interesting 0 (41s)
```
# ===== results/family_commidem_5_3.stdout.txt =====
```
progress 200 {'E/nochain': 200}
progress 300 {'E/nochain': 300}
commidem 5 300 {'E/nochain': 300} interesting 0 (805s)
```
# ===== results/family_leftq_4_1.stdout.txt =====
```
progress 900 {'E/nochain': 888, 'P/chain': 12}
progress 1000 {'E/nochain': 987, 'P/chain': 13}
leftq 4 1000 {'E/nochain': 987, 'P/chain': 13} interesting 0 (192s)
```
# ===== results/two_section3.stdout.txt =====
```
{'P/two=False': 1077, 'E:rel/two=True': 17942, 'E:abs/two=True': 640, 'E:abs/two=False': 24} (24s)
```
