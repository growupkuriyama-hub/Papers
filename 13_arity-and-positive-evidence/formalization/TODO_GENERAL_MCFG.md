# Lean targets for arbitrary MCFGs (27 December 2026)

**Progress on 28 December.** Items 1 and 2 are done, and so is the first step of
item 7: `P13/GeneralGrammar.lean`, `P13/GeneralThickness.lean` and
`P13/GeneralSurround.lean`. Lemma 3.11 and Proposition 8.2 also have proofs. The former
Proposition 5.7 is no longer in the manuscript. Items 3 to 6, the rest of 7
and item 8 are open. The numbers below are those of 27 December.

The manuscript now states the upper bounds for arbitrary trim MCFGs, whose
components may be empty. The checked proofs treat good grammars. The learners
`Rec` and `MRec` still use good templates. A possible order of work:

1. Definition 2.2: templates with empty components, `good` as a property of a
   template, yields in tuples of possibly empty words.
2. Lemma 2.4: (a) the words around a node and replacement of its subtree,
   (b) the inequalities for thickness, where a least yield may have length zero.
3. Lemma 4.2: states for nonempty components and a mark for empty ones.
4. Section 5.2: protect the first f+4 copies and the last one; the collecting
   copy among the first f+1 copies avoids the positions of empty components;
   at most f*r*H+d stretches; records with empty entries.
5. Section 3.2: sorts, traces and the good grammar of sorts with language
   L minus the empty word; all traces of a sort are equivalent.
6. Proposition 3.5 with one context for each sort.
7. Corollary 3.6: Step 1 (short surrounding with chosen gaps nonempty),
   Step 2 (moving one letter), Step 3 (contexts along chains of annotated rules).
   Step 2 is a statement about words and contexts only. It needs no grammar once
   Theorem 2.9(ii) is available, and is a good first target.
8. Theorems 2.7 and 2.9 for these presentations.

Also without a Lean witness: Propositions 5.6 and 5.7, and the forms of
Definition 3.1 with the rule from the start symbol to the empty word and with
equal names in (U). Proposition 5.7 uses Parikh's theorem and Theorem 2 of Ho
(2018).
