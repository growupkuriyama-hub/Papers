# A decidable sufficient condition beyond regular semigroups

**PROVED (depending on 02-v3).** Let $s:\Sigma^+\twoheadrightarrow S$ be fixed and let the minimal ideal $K$ of $S$ be a group. For a positive integer $D$ define
\[
E_D=\{s(w): |w|=D,\ s(w)\notin K\}.
\]
Suppose each element of $E_D$ is an idempotent named by exactly one length-$D$ word, and $ef\in K$ for any ordered pair of distinct $e,f\in E_D$. Then there are polynomial expanded evidence bounds in ordinary thickness and grammar size, for the standard fixed-typing learner on words and on left-regular unary trees. If there are no outside length-$D$ products these hypotheses are vacuous and all outside words have length $<D$.

Indeed a word outside $K$ has each complete aligned block outside $K$, and all these blocks must be the same: distinct consecutive block types would give a factor in $K$. The repeated block has an idempotent type, hence its group coordinate under $\pi:S\to K$ is the identity. This is exactly the input property used in the [joint block proof](REGULAR_UPPER.md), Sections 2–4. Its transducer, star semilattice, decoding of short representatives, and finishing of types in $K$ require no other use of regularity. The previous note proves this condition automatically in the regular group-minimal-ideal case when F holds.

**Decision method.** Given an explicit finite multiplication table and generator images, compute the vector $c_n(x)=\min(2,\#\{w:|w|=n,s(w)=x\})$. Initialize at $n=1$ from the letters and iterate
\[
c_{n+1}(x)=\min\!\left(2,\sum_{(y,a):,y s(a)=x}c_n(y)\right).
\]
This is a deterministic map on at most $3^{|S|}$ states, so iteration to its first repetition decides whether any $D$ passes the displayed tests. It uses length profiles, not enumeration of all words. This is not a polynomial-time bound in the semigroup table size. If $D$ works, all positive multiples of $D$ work as well by the repeated-block observation.

**A genuinely nonregular example.** Take a Brandt semigroup and adjoin one absorbing-to-zero spur $r$ (all products involving $r$ equal zero). Use a cycle typing for the Brandt part and one new letter for $r$. At $D$ divisible by the Brandt cycle length times its group order and at least two, every occurrence of $r$ in a length-$D$ word yields zero, so the condition holds. This proves polynomial data for a nonregular typing not covered by the regular theorem.

**Boundary of the proposed criterion.** The three-element associative semigroup
\[
S=\{0,e,r\},\quad e^2=e,\quad er=r,\quad re=r^2=0
\]
(with zero absorbing) typed by $a\mapsto e,b\mapsto r$ satisfies F: the sole bad fibre is $a^+$. But every length $D\ge1$ has an outside nonidempotent type $s(a^{D-1}b)=r$, so no $D$ works. This disproves equivalence of F with the **block criterion**, not equivalence of F with polynomial evidence. It cleanly separates the proved upper argument from the remaining problem.
