# PROVED no-go for a uniform unary recursive construction

This rules out an entire proposed grammar schema, not the existence
of a counterexample to the cyclic upper bound.

Let \(a\) be the only unary permutation symbol, acting on the two
states by either the identity or the flip, and let \(R,S\) be unary
constant symbols. They may have either value and may be the same
symbol. Fix a leaf \(\ell\), \(m\ge1\), and \(p,q,r\ge0\). Write
words as chains above the leaf, in root-to-leaf order. Consider
\[
V_0=\{a^m\},\qquad
V_i=a^p V_{i-1}a^q V_{i-1} a^r\ \cup\ R V_{i-1} S.
\]
Juxtaposition denotes independent choices in a concatenation, not
copying the same word. These are rank-one presentations with bounded
rule arity two after template normalization. Then \(V_4[\ell]\) is
not canonically typed-substitutable. Indeed there is a sort-one
violation when \(p+r>0\), and a sort-zero one when \(p=r=0\).

## Case \(t=p+r>0\)

The unique pure word at level \(i\) has length \(M_i\), with
\(M_0=m\) and \(M_i=2M_{i-1}+p+q+r\). A level-four word with exactly
two reset occurrences, with \(a^m\) between them, must have exactly
one bracket choice, at level one: one reset choice inserts two
reset occurrences and, if no other bracket choice is used, the
argument at higher levels would have length \(M_j>m\). This is valid
also when \(R=S\). Thus the words with that single deepest reset have
form \(a^{x_j}R a^m S a^{y_j}\), where the \(x_j\) are strictly
increasing and \(x_j+y_j=C\) is constant. The first five possible
prefix lengths are
\[
x_1,\quad x_1+D,\quad x_1+2D+t,\quad x_1+3D+t,
\quad x_1+4D+3t,
\qquad x_1=3p,\quad D=M_1+q.
\]
In fact the three binary levels above the reset cause independent
right-child offsets \(M_1+q=D\), \(M_2+q=2D+t\),
and \(M_3+q=4D+3t\); choosing left instead adds zero after the
shared \(p\) padding. These offsets also prove that no unlisted
prefix length lies between consecutive displayed ones.

Choose \(d=D\) if \(a\) is the identity or if \(t\) is even.
Then \(x_1+d=x_2\) and \(x_2+d\) lies strictly between \(x_2\)
and \(x_3\). If \(a\) flips and \(t\) is odd, choose \(d=3D+t\).
Since \(D=2m+p+r+2q\) is odd, this \(d\) is even; now
\(x_1+d=x_4\) and \(x_2+d\) is strictly between \(x_4,x_5\).
In each case \(y_2\ge x_5-x_2>d\), since \(y_5\ge0\).

Set \(Z=a^{x_1}R a^m S a^d\) and \(Z'=a^{x_1+d}R a^m S\).
They are rank-one factors of the same type: their outermost
reset is \(R\) and the two leading powers induce the same
permutation. The pair of empty outer prefix and plug
\(a^{y_1-d}[\ell]\) accepts both, since the two outputs put the
reset at \(x_1\) and \(x_1+d\), respectively, and both have
the required right length. The outer prefix \(a^{x_2-x_1}\)
and plug \(a^{y_2-d}[\ell]\) accept \(Z\), producing the reset
at \(x_2\), but not \(Z'\), which would put it at the absent
\(x_2+d\). Hence the rank-one distributions differ.

## Case \(p=r=0\)

Now \(M_i=2^i(m+q)-q\). Let
\[
s=a^{M_2} S[\ell],\qquad
s'=a^{M_1} S a^{M_2+q}[\ell].
\]
These two ground plugs have the same type, since their first
reset is \(S\) and \(M_2-M_1=2(m+q)\) is even. The common
outer prefix \(a^{M_3+q}R\) combines a pure left level-three
word with a right level-three word. For \(s\) the right word
is a reset around the pure level-two word. For \(s'\) the right
word is binary, with a reset around the pure level-one word
on the left and the pure level-two word on the right. Therefore
both completions belong to \(V_4[\ell]\).

The other prefix \(R a^{M_3-M_2}\) accepts \(s\): it produces
a root bracket around the pure level-three word. It does not
accept \(s'\). Its completion starts with \(R\), contains just
two reset occurrences, and ends with exactly \(M_2+q>0\) copies
of \(a\) above the leaf. Hence it is not a root reset word.
In a binary root word with these properties, the one bracket
choice has to be wholly in the left level-three child, since the
word begins with a reset. The right child is therefore pure
of length \(M_3\), forcing at least \(M_3+q\) copies of \(a\)
after the last reset. Since \(M_2<M_3\), this is impossible.
The two ground distributions differ.

## PROVED companion observation: pure rigidity for finite targets

In any finite canonically typed-substitutable tree language on
a cyclic two-state observer, two different powers \(a^i,a^j\)
of the same transformation type cannot share an accepting
rank-one application, even if there are branching symbols. If
\(i<j\) shared, substitutability would give equal distributions.
At any occurrence of \(a^i\), replace it by \(a^j\); the result
again contains the first \(i\) nodes of this enlarged run at
the same address. Repeat, obtaining infinitely many larger
accepted trees, a contradiction. The argument includes \(i=0\).

Consequently a realizable (productive and reachable) rank-one
nonterminal's pure-permutation-type yield in a finite language
cannot admit a different, shorter representative of that type:
any representative with the same nonempty distribution is
another accepted occurrence, whose type forces it to be a
pure power \(a^j\), and the pumping argument forces \(j=i\).
Here “pure type” means permutation, and the observer has exactly
one unary permutation and only constant other positive-arity
operations. This does not establish an evidence lower bound, nor
say that representatives of constant type behave the same way.
