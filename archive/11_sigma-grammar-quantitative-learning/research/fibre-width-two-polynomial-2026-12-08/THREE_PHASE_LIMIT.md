# Both extreme spines can fail to have linear returns in width three

**PROVED structural obstruction, not an evidence lower bound.** Use three phases \(A,B,C\) and binary rules throughout. Always let
\[
 A_i\to A_{i-1}C_{i-1},\qquad B_i\to C_{i-1}B_{i-1}.
\]
On ordinary levels \(C_i\to C_{i-1}C_{i-1}\); on a switching level \(C_i\to A_{i-1}B_{i-1}\). Take \(k\) ordinary bands of \(k\) levels, separated by \(k-1\) switching levels, with \(k\ge2\). All level-zero phases may be assigned the unit letter \(a\).

Along a first-child spine, phase \(A\) stays \(A\) forever. Any spine starting in \(B\) goes to \(C\) in one step, and a spine in \(C\) stays there until the first switching level, which takes it to \(A\). Thus there are at most \(k+1\) steps outside \(A\) before settling there, regardless of the starting level. In an ordinary band, the expansion from \(A\) to any depth not crossing a switch contains exactly one \(A\), the first one. Hence after settling, a repeated first descendant in a window of fixed depth at most \(D\) is possible only if the window crosses a switch. There are at most \(O(Dk)\) such positions. Symmetrically, on a last-child spine the settled phase is \(B\), with exactly one ordinary descendant \(B\) at the end, giving the same bound. Consequently neither extreme strategy nor taking the better one guarantees \(\Omega(H)\) bounded-depth returns in width three, where \(H=k^2+k-1\).

This refutes the possible extension of the **geometry of the two-extremes proof**, not a polynomial evidence theorem. Indeed the same family is covered by the explicit bridge argument in [LAYERED_BRIDGES.md](LAYERED_BRIDGES.md), which uses a nonextreme route through \(C\) and retains short exits in mixed fixed gaps. The counterexample therefore also diagnoses exactly why one must allow a position other than the two ends.
