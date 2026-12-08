# Two-sided literal state decorations can have exponential ordinary thickness

**PROVED obstruction to one proposed upper-bound method, not to F.** Let $R=\{0,1\}\times\{0,1\}$ be the rectangular band with $(i,j)(k,l)=(i,l)$, and let $S=R^1$ with a fresh identity. Use a fixed onto alphabet with one letter $a$ of identity type and a distinct letter for each member of $R$. Denote the letters of types $(1,1)$ and $(0,0)$ by $b,c$ respectively. F holds, since $1$ is the only bad idempotent and its positive fibre consists of $a^+$.

For $n\ge0$ consider the binary grammar for the **universal** language of nonempty words over this alphabet, with the following redundant branch. Let
\[
A_0\to a\mid b,\qquad A_i\to A_{i-1}A_{i-1}\mid b\quad(1\le i\le n).
\]
The start can use $c A_n c$ (binary auxiliary) or the standard constant-size grammar for all nonempty words. All displayed nonterminals are productive/reachable; size is $O(n)$, ordinary thickness is bounded, and the target language is untyped substitutable. From $A_i$ the only unit yield is $a^{2^i}$, and every other yield has type $(1,1)$.

A natural two-sided decoration uses prefix and suffix types at each block boundary. Take unit-size blocks, and the cell of $A_n$ in the occurrence $c A_n c$ requiring prefix product to be $(0,0)$ both before and after the cell, and suffix product to be $(0,0)$ both afterwards and beforehand. These are reachable actual boundary states: use the all-$a$ branch. For a raw yield $x$ the cell imposes $(0,0)s(x)=(0,0)$ and $s(x)(0,0)=(0,0)$. It rejects every nonunit yield of $A_n$, since $(0,0)(1,1)=(0,1)$ and $(1,1)(0,0)=(1,0)$. The cell therefore derives only the decorated $a^{2^n}$ and is retained in the reduced product grammar. Ordinary thickness of this product grammar is exponential. The example also works for either of the two individual boundary-action tests, and with fixed larger homogeneous block sizes dividing $2^n$ (the thickness in block tokens is scaled only by that fixed block size).

So although a pair of exact left and right actions can recover a rectangular coordinate of a mixed factor, filtering with these states cannot be asserted to preserve ordinary thickness. The actual language above has very short evidence; this is neither an evidence lower bound nor a counterexample to condition F. A sufficient-side proof for arbitrary completely simple minimal ideals must avoid this particular literal product-grammar argument or shorten distributions first.
