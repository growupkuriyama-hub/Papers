import P11.FactorPieceIntervals

/-! Bounded outside-type yields in the extended slice grammar.
The factorization forest itself is supplied with a uniform height
bound, and the proof derives the full quantitative consequence. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension

open FreeMonoid
variable {N A M : Type*} [Monoid M] [Fintype N] [Fintype M]
variable {G : BinaryCFG N A} {X Y : N} {s : FreeMonoid A →* M}
variable {eligible : A → Prop} {C : ℕ}

omit [Fintype N] [Fintype M] in
private theorem leafBound_table (tab : PureTable G s eligible C)
    (p : Deriv G tab.rules X) : LeafBound (max 1 C) p := by
  induction p with
  | leaf => exact Nat.le_max_left ..
  | lit h hn => exact (tab.length_le h).trans (Nat.le_max_right ..)
  | unit _ _ ih => exact ih
  | fork _ _ _ ih₁ ih₂ => exact ⟨ih₁,ih₂⟩

/-- Shortest typed derivations are short whenever the literal word
has a bounded partition into singletons and pure idempotent pieces. -/
theorem best_length_of_pieceCover (tab : PureTable G s eligible C)
    (hid : ∀ a, eligible a → s (FreeMonoid.of a)*s (FreeMonoid.of a)=s (FreeMonoid.of a))
    {L : ℕ} (p : Deriv G tab.rules X) (hb : p.Best s)
    (cover : PieceCover eligible p.yield L) :
    p.yield.length≤(1+2*L*(Fintype.card N*Fintype.card M))*max 1 C := by
  let cuts := (boundaries 0 cover.pieces).toFinset
  have hsmall (Y : N) (q : Deriv G tab.rules Y) (ct : Context G tab.rules Y X)
      (he : ct.plug q=p) (hc : cutsIn cuts (0+ct.leftWord.length) q.yield.length=∅) :
      q.yield.length≤max 1 C := by
    have hword : p.yield=ct.leftWord++q.yield++ct.rightWord := he ▸ ct.plug_yield q
    have hfull := congrArg List.length (cover.spell.trans hword)
    simp only [List.length_append] at hfull
    have hL : ct.leftWord.length+q.yield.length ≤ 0+cover.pieces.flatten.length := by omega
    have hn := List.length_pos_of_ne_nil q.yield_ne_nil
    obtain ⟨w,hw,u,v,heq⟩ := inside_piece cover.pieces 0 ct.leftWord.length q.yield.length
      (Nat.zero_le _) hn hL (by
        intro j hj hinside
        have hmem : j ∈ cutsIn cuts (0+ct.leftWord.length) q.yield.length :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj,by simpa using hinside⟩
        change j ∈ cutsIn cuts (0+ct.leftWord.length) q.yield.length at hmem
        rw [hc] at hmem
        exact Finset.not_mem_empty _ hmem)
    have hs : (p.yield.drop ct.leftWord.length).take q.yield.length=q.yield := by
      rw [hword]
      have hh : (ct.leftWord++q.yield++ct.rightWord)=(ct.leftWord++(q.yield++ct.rightWord)) := List.append_assoc ..
      rw [hh,List.drop_left,List.take_left]
    rw [cover.spell,Nat.sub_zero,hs] at heq
    rcases cover.admissible w hw with h₁ | ⟨a,ha,h₂⟩
    · have ht := congrArg List.length heq
      simp only [List.length_append] at ht
      exact (show q.yield.length≤1 by omega).trans (Nat.le_max_left ..)
    · have hq : q.Pure a := by
        intro b hb
        apply h₂ b
        rw [heq]
        exact List.mem_append_left _ (List.mem_append_right _ hb)
      have hbest := ct.best_focus s q (he.symm ▸ hb)
      exact (tab.best_pure_length_le ha (hid a ha) q hbest hq).trans (Nat.le_max_right ..)
  have hb' := length_le_cuts cuts (max 1 C) p 0 (leafBound_table tab p) hsmall
  have hcut : (cutsIn cuts 0 p.yield.length).card≤L := by
    apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
    exact (List.toFinset_card_le _).trans (by simpa only [boundaries_length] using cover.count_le)
  exact hb'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcut) (hb.height_le s)) 1))

def outsideBound (depth labels types pureCost : ℕ) : ℕ :=
  (1+2*2^depth*(labels*types))*max 1 pureCost

/-- Given bounded factorization prefixes, every outside-ideal type
realized at a label has a short same-type yield in the conservative
literal extension. The uniform forest existence premise remains
separate. -/
theorem exists_short_outside (tab : PureTable G s eligible C) {J : M → Prop} (hJ : IdealPred J)
    (hF : PureFibre s J eligible)
    (hid : ∀ a, eligible a → s (FreeMonoid.of a)*s (FreeMonoid.of a)=s (FreeMonoid.of a))
    (depth : ℕ) (forest : ∀ w : List A, w≠[] → ForestPrefix s depth w)
    (p : G.Parse X) (hp : ¬J (s (ofList p.yield))) :
    ∃ q : Deriv G tab.rules X, q.eval s=s (ofList p.yield) ∧
      q.yield.length≤outsideBound depth (Fintype.card N) (Fintype.card M) C := by
  obtain ⟨q,hq,hbest⟩ := (Deriv.lift (R:=tab.rules) p).exists_best s
  simp only [Deriv.eval,Deriv.lift_yield] at hq
  have hq' : ¬J (wordValue s q.yield) := by
    change ¬J (s (ofList q.yield))
    rwa [hq]
  obtain ⟨cov⟩ := forest_piece_cover s hJ hF (forest _ q.yield_ne_nil) hq'
  exact ⟨q,hq,best_length_of_pieceCover tab hid q hbest cov⟩

/-- Type equality alone does not imply distribution equivalence.
Reachability and typed substitutability supply the common context
after an actual restoration to the old grammar. -/
theorem outside_word_representative (tab : PureTable G s eligible C) {J : M → Prop}
    (hJ : IdealPred J) (hF : PureFibre s J eligible) (hs : WordSubst G.lang s)
    (hid : ∀ a, eligible a → s (FreeMonoid.of a)*s (FreeMonoid.of a)=s (FreeMonoid.of a))
    (depth : ℕ) (forest : ∀ w : List A, w≠[] → ForestPrefix s depth w)
    (p : G.Parse X) (hp : ¬J (s (ofList p.yield))) (ct : ParseContext G X Y) (hY : Y ∈ G.initial) :
    ∃ w : List A, w≠[] ∧ s (ofList w)=s (ofList p.yield) ∧
      w.length≤outsideBound depth (Fintype.card N) (Fintype.card M) C ∧
      WordDist G.lang (ofList p.yield) (ofList w) := by
  obtain ⟨q,he,hl⟩ := exists_short_outside tab hJ hF hid depth forest p hp
  obtain ⟨r,hd,ht,_⟩ := q.restore s tab.safe
  have htype : s (ofList p.yield)=s (ofList r.yield) := he.symm.trans ht.symm
  have hdist := hs htype ⟨ofList ct.prefixWord,ofList ct.suffixWord,
    ct.plug_mem_lang hY p,ct.plug_mem_lang hY r⟩
  exact ⟨q.yield,q.yield_ne_nil,he,hl,hdist.trans hd⟩

end P11.FixedTyping.BinaryCFG.LiteralExtension
