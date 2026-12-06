# MCFG RECOVERY (relation to 02-v4 / v1 / v2)

Model match:
- 02-v4: typing s: Sigma^+ -> S onto, fresh completion S#, componentwise s^(d) on tuples; "good" presentations
  (eps-free, nondeleting, nonpermuting, nonmerging); class C^mcf_{f,s} of (f,s)-tuple-substitutable f-MCFLs with
  admissible sentence contexts (nonempty inner gaps).
- 11: Sigma^f_mcfg with all linear nondeleting templates (Yoshinaka 2015 Ex. 3); componentwise typing; eps-free grammars.
  Contexts = function representations of the signature (all templates), not only sentence contexts.
  => The class C_h of 11 for Sigma^f_mcfg is NOT shown to coincide with C^mcf_{f,s}; only the typed-thickness bound is compared.

Recovered:
- polynomial typed thickness for S in LG at every fan-out (thm:mcfg) -- degree much worse than 02-v4 (O(||G|| theta) reps).
- For nonabelian groups the proof uses 02-v4's block-replacement lemma => reorganisation, not independent proof.
- Extension: permuting/merging templates allowed for the tau bound.

Not recovered:
- the O(||G||^2 theta) data bound and its tightness (Thm B linear factor);
- the sentence-interface control of v1 (component order / boundary-interval monoid values): this is an EXTERNAL
  (context-side) type, not a homomorphic image of the tuple algebra; in 11's model it would have to be a typing of
  contexts, which Definition typing does not provide. Not attempted.
- fan-out-two LG necessity (open problem op:fanout-two): untouched. prop:empty is about empty components with the
  trivial typing and does NOT bear on op:fanout-two (which assumes good presentations). No NO-GO of 02-v4 contradicted.


## Round 2

No new all-fan-out MCFG theorem in this checkpoint. The noncommutative case retains the block-replacement dependency. The empty-component witness remains a typed-thickness obstruction, not a data lower bound. Core RTG/CFTG separation and small-carrier theorem do not use the MCFG estimates.
