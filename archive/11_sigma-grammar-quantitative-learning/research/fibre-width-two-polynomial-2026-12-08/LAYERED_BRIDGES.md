# Mixed short bridges across switching levels

**PROVED.** For the three-phase system of [the preceding note](THREE_PHASE_LIMIT.md), allow switches at arbitrary positive levels separated by at least three (not necessarily equally spaced). Suppose all level-zero operands have a pure rule to \(a\), \(s(a)=1\) in a finite monoid typing, and all used phase labels have nonempty short exits of length \(\le T'\), of arbitrary raw types. Other rules are allowed in a reduced grammar for a substitutable target. Every live \(A_H,B_H,C_H\) pure yield has a polynomially short pure distribution representative. In particular the explicit width-three geometry that defeats linear return counting at either extreme is nevertheless polynomial. This is a restricted width-three result, not a general width-three theorem.

## 1. The \(C\)-route and its fixed non-pure gaps

From a live \(C_h\), on an ordinary step expand to \(C_{i-1}C_{i-1}\). Either descend to the first \(C_{i-1}\) without emitting a code, or output its short exit as a code and then descend to the second. Thus a code at level \(j=i-1\) has value \(2^j\), and the continuation is independent of selecting that slot. At a switch \(i\ge2\), expand through two levels:
\[
 C_i\ \Longrightarrow\ A_{i-1}B_{i-1}\ \Longrightarrow\
 A_{i-2} C_{i-2} C_{i-2} B_{i-2}.
\]
Emit the short exit of \(A_{i-2}\) as a fixed bridge and continue through the first \(C_{i-2}\). Put the remaining operands on the hanging suffix. At most one level is skipped at each switch. If the starting level is itself a switch, first choose the live \(C_{h-2}\); this loses at most two levels and avoids a missing upper neighbouring \(C\)-state in the proof below. Constant small heights are immaterial.

The first path in section 2 through each ordinary pair and the defined switch expansion describes a canonical route through all levels except at most one skipped per switch. The path choosing actual codes has the same available labels and levels. Every used switch \(i\) below the start has a live \(C_{i+1}\) on that route, with an ordinary rule, because switches are separated by at least three. Taking short exits for the hanging suffix and a short original reaching context gives polynomial literal length, even though the pure blocks skipped by bridges are large when expanded.

Let \(P\) be the least pure positive period or infinity. Work below the largest \(m\le H\) with \(2\cdot 2^m\le P\), or \(m=H\) if no period. From \(C_H\) the canonical route reaches a live \(C_h\) with \(h=m\) or \(m-1\); removing a possible initial switch loses at most two more levels. For a top \(A_H\) or \(B_H\) start with its live \(C_{H-1}\); this too only changes height by a constant. If no positive cutoff exists the period is bounded already. The sum of all ordinary slot values below the cutoff is then less than \(P\) for finite \(P\).

## 2. Smallest bridge per raw type fixes all higher commutations

For each raw short-bridge type \(t\) on the cutoff route, choose its smallest bridge level \(j_t=i-2\), with short exit \(\alpha_t\) of \(A_{j_t}\). The two \(C_i\)'s under the ordinary \(C_{i+1}\) each contain that \(A_{j_t}\) at their first position after two steps. Their start difference is \(2^i=2^{j_t+2}\). This gives \(\alpha_t a^{2^{j_t+2}}\sim a^{2^{j_t+2}}\alpha_t\), by replacing one such \(A_{j_t}\) or the other and using a common context and equal unit-padded types. At any higher bridge \(A_j\) of the same raw type \(t\), there is a leftmost \(A_{j_t}\) via the permanent first \(A\)-chain. Comparing its short exit with only the lowest replacement shows that its exit is equivalent to \(\alpha_t a^{2^j-2^{j_t}}\), and hence commutes with \(a^{2^{j_t+2}}\) too.

Delete the level positions \(j_t,j_t+1\) for all bridge types (at most \(2|S|\) positions). Among the resulting \(O(|S|+1)\) uninterrupted height intervals choose one with the most ordinary slots. At least a constant fraction of the route's original steps are ordinary: each switch costs two levels and switches are spaced by at least three. Thus some interval has \(\Omega_s(m)\) ordinary slots up to additive constants. For every bridge of that interval, its smallest representative level \(j_t\) is below the interval by at least two; by definition it cannot be above a bridge of the same type. It follows that every bridge exit in this interval commutes with \(a^{2^j}\) for **every** ordinary slot level \(j\) of the interval.

## 3. Permute one class of \(C\)-exits through the bridges

Among the ordinary slots in the interval choose a largest class of equal raw short-exit type. Write \(\eta\) for the smallest chosen exit, at level \(j_*\). The two equal \(C_{j_*}\)'s of its ordinary parent witness commutation of \(\eta\) with \(a^{2^{j_*}}\). Every higher selected \(C_j\) has a copy of that \(C_{j_*}\) along the route; its position relative to the start and end is a multiple of \(2^{j_*}\) because the distinguished parse is uniform binary. Comparing the whole exit with only that replacement shows \(c_j\sim a^{2^j-2^{j_*}}\eta\). The offset powers commute with \(\eta\) and, by §2, with every bridge between the selected slots. Thus the product of any permutation of the selected codes with the **fixed literal bridge gaps** has canonical form
\[
 a^{V-M2^{j_*}} Z,
\]
where \(V\) is its total annotated value, and \(Z\) is the same template of \(M\) copies of \(\eta\) and the fixed gaps. The output can be cut before the highest chosen slot and after the lowest, treating everything beyond the selected span as a short exterior context or a suffix with short exits. An actual packed sentence is accepted, so every permutation is accepted there.

Use the [gap-index interchange record](../fibre-phase-returns-2026-12-08/WRAPPED_DUPLICATION.md#3-splice-with-a-slot-aware-record). Recording the abstract slot or fixed gap containing each endpoint is what preserves the same literal bridge gap sequence. Matching records also preserve the number of variable codes. The difference of distinct subset sums is nonzero and less than \(P\); two accepted canonical forms differing this way would give a smaller pure period. The factorial counting bound gives \(M=O(\log Q)\), hence \(m=O_s(\log Q)\) since the interval and class were selected by two finite pigeonholes. As before either the actual pure length or a positive shortening period is polynomial, proving the claim.

The proof uses the permanent \(A\)-chain to transfer a bridge commutation upward; it does not assume the raw types of the \(A\)-bridges coincide with the selected \(C\)-codes or that all bridges have a common group type. It also needs the isolated switching geometry to witness two small bridge sites. Without those hypotheses a new argument is needed.
