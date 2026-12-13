# A single image-size argument for both one-hole estimates

Research checkpoint, 13 Dec 2026. Starting from eb9ad8fc. No new assumption on G.
Keep the old Crossing lemma. Act faithfully on the right on S with a fresh identity.
Write i(x) for image size, which never increases on either multiplication.
Set P=(2h+1+N)τ, b=|A|. The key difference from the earlier descent is to
bound the *changed word* independently of the span of the original interval.

Fix R=min(ν,ρ(A)). No context accepts distinct A^i,A^j with 1≤i,j≤R,
by moving the common copies into the context. In any aligned interval J
of A^R, suppose every B-copy window (B≥2) contains an aligned subinterval
admitting a change on disjoint whole subtrees to a word of ≤cP letters
and image size ≤d. There is no need to assume these changes pass the test.
Then either

* |J| in copies is O_{s,A,c}(N² B P²), or
* some aligned subinterval of J admits a change with ≤c'P letters
  and image size <d, with c' depending only on s,A,c.

Proof. Use the final third of J, dropping two copies at each end. Count
binary nodes ≥b(B+2) letters wholly inside. With a such nodes and ≤2h+1
forest roots the maximal small subtrees number ≤a+2h+1 by binary
branching (suppress unit nodes). Thus there are Ω(|J|/B) binary nodes
above threshold in the long case. In each, change the guaranteed
subinterval and shorten both exteriors by their covers. Round out and
add one unmodified A each side. The result has O_c(P) letters,
image size ≤d and value x=exe. Group by label and rounding widths.
Comparable nodes in one group are impossible, without annotated
minimality: contracting them shortens the aligned power by a positive
whole number of copies (upper node binary), leaving at least one.
Thus keep every third node and transplant ONE modified yield to all
retained nodes, Ω(|J|/(NB)) disjoint sites. Only the resulting length
matters. Changes need not be nonincreasing. Equal rounding widths
give identical fragments. If a cover cut meets a chain of equal-yield
unit nodes, use roots inside the selected node.

At any r=2|S|+1 sites install their common word z, shorten all adjacent
gaps by their covers. The prefix ending at each chosen site has
length ≤c'P, type ux, x=s(z), so its image lies in im(x). Unless
the second alternative holds, every such image is im(x) by size.
Three equal prefix products give two consecutive returns to x by
the pointwise cancellation in the former Lemma 5.4. Double counting
and the old two-split argument apply: for fixed endpoints there are
Ω(|J|/(NB)) middle indices, but Crossing bounds them by O(NP²).
All modified segments use disjoint original sites and intervening
covers. External shortening costs ≤2(2h+1)τ+Nτ. The same 3D bound applies.

Iterate starting at B=2, c=b, d=i(e) (keep one copy). The new span
threshold multiplies by O(N²P²), the new output budget only by a
constant. The second alternative becomes impossible at minimum image.
Thus with l distinct attainable image sizes at most i(e),
R=O_{s,A}((N²P²)^l). Unlike the earlier cubic recurrence on B, the
degree grows only linearly with the number of image sizes.
For the diagonal start directly at minimum image, c=O_s,A(1), B=O_s(P)
by the original width argument and the commuting fibre condition.
This gives R=O(N²P³)=O_s(N⁵τ³) for h=O_s(N). The need for a second
antichain argument, typed minimality in the local lemma, and the second
factorization-forest application disappears. The separate width lemma
continues to count arbitrary disjoint factors.
