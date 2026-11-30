import KuriyamaMathlib.Learning.ExtendedNormalizedAtoms

/-! The explicit length-first word order and lexicographic context
order used in the normalized extended presentation. Rank letters by
the number of their strict predecessors; a finite alphabet then
gives a bounded radix encoding for equal-length words. -/
namespace KuriyamaMathlib.BracketedDoubling

noncomputable def atomLetterRank (lt : Letter → Letter → Prop) (a : Letter) : Nat := by
  classical
  exact (Finset.univ.filter (fun b => lt b a)).card

theorem atomLetterRank_lt_six (lt : Letter → Letter → Prop) (a : Letter) :
    atomLetterRank lt a < 6 := by
  classical
  unfold atomLetterRank
  have h := Finset.card_le_card (Finset.filter_subset (s := (Finset.univ : Finset Letter)) (fun b => lt b a))
  have hc : (Finset.univ : Finset Letter).card=5 := by decide
  omega

theorem atomLetterRank_strict (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {a b : Letter} (h : lt a b) :
    atomLetterRank lt a < atomLetterRank lt b := by
  classical
  unfold atomLetterRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,htrans x a b (Finset.mem_filter.mp hx).2 h⟩
  · intro he
    have hm : a ∈ Finset.univ.filter (fun x => lt x b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [← he] at hm
    exact hirr a (Finset.mem_filter.mp hm).2

noncomputable def atomWordCode (lt : Letter → Letter → Prop) : Word Letter → Nat
  | [] => 0
  | a::p => atomLetterRank lt a * 6^p.length + atomWordCode lt p

theorem atomWordCode_bound (lt : Letter → Letter → Prop) (p : Word Letter) :
    atomWordCode lt p < 6^p.length := by
  induction p with
  | nil => decide
  | cons a p ih =>
    have ha := atomLetterRank_lt_six lt a
    have hm := Nat.mul_le_mul_right (6^p.length) (show atomLetterRank lt a ≤ 5 by omega)
    simp only [atomWordCode,List.length_cons,pow_succ]
    omega

theorem atomWordCode_lex (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (p q : Word Letter) (hlen : p.length=q.length)
    (hlex : atomLex lt p q) :
    atomWordCode lt p < atomWordCode lt q := by
  induction p generalizing q with
  | nil =>
    have he : q=[] := List.length_eq_zero_iff.mp hlen.symm
    subst q
    exact False.elim hlex
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      have he : p.length=q.length := by simpa using hlen
      rcases hlex with hab | ⟨hab,hpq⟩
      · have hr := atomLetterRank_strict lt hirr htrans hab
        have hb := atomWordCode_bound lt p
        have hm := Nat.mul_le_mul_right (6^p.length)
          (show atomLetterRank lt a+1 ≤ atomLetterRank lt b by omega)
        rw [Nat.add_mul,one_mul] at hm
        simp only [atomWordCode,← he]
        omega
      · subst b
        have hh := ih q he hpq
        simp only [atomWordCode,← he]
        omega

theorem atomShortlex_wf (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    WellFounded (atomShortlex lt) := by
  let f : Word Letter → Nat × Nat := fun p => (p.length,atomWordCode lt p)
  have hw : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) f) :=
    InvImage.wf f (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  apply hw.mono
  intro p q h
  rcases h with h | ⟨he,h⟩
  · exact Prod.Lex.left _ _ h
  · have hc := atomWordCode_lex lt hirr htrans p q he h
    change Prod.Lex (· < ·) (· < ·) (p.length,atomWordCode lt p) (q.length,atomWordCode lt q)
    rw [he]
    exact Prod.Lex.right _ hc

theorem atomPairOrder_wf (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    WellFounded (atomPairOrder lt) := by
  let h : WellFoundedRelation (Word Letter) :=
    ⟨atomShortlex lt,atomShortlex_wf lt hirr htrans⟩
  apply (Prod.lex h h).wf.mono
  intro c d hcd
  rcases c with ⟨p,q⟩
  rcases d with ⟨p',q'⟩
  rcases hcd with hlt | ⟨he,hlt⟩
  · exact Prod.Lex.left _ _ hlt
  · change p=p' at he
    subst p'
    exact Prod.Lex.right _ hlt

theorem atomLex_trichotomy (lt : Letter → Letter → Prop)
    (htotal : ∀ a b, lt a b ∨ a=b ∨ lt b a) (p q : Word Letter) :
    atomLex lt p q ∨ p=q ∨ atomLex lt q p := by
  induction p generalizing q with
  | nil => cases q <;> simp [atomLex]
  | cons a p ih =>
    cases q with
    | nil => simp [atomLex]
    | cons b q =>
      rcases htotal a b with hab | hab | hab
      · exact Or.inl (Or.inl hab)
      · subst b
        rcases ih q with h | he | h
        · exact Or.inl (Or.inr ⟨rfl,h⟩)
        · exact Or.inr (Or.inl (by rw [he]))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))
      · exact Or.inr (Or.inr (Or.inl hab))

theorem atomShortlex_trichotomy (lt : Letter → Letter → Prop)
    (htotal : ∀ a b, lt a b ∨ a=b ∨ lt b a) (p q : Word Letter) :
    atomShortlex lt p q ∨ p=q ∨ atomShortlex lt q p := by
  rcases lt_trichotomy p.length q.length with h | he | h
  · exact Or.inl (Or.inl h)
  · rcases atomLex_trichotomy lt htotal p q with h | h | h
    · exact Or.inl (Or.inr ⟨he,h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨he.symm,h⟩))
  · exact Or.inr (Or.inr (Or.inl h))

theorem atomPairOrder_trichotomy (lt : Letter → Letter → Prop)
    (htotal : ∀ a b, lt a b ∨ a=b ∨ lt b a) (c d : Context Letter) :
    atomPairOrder lt c d ∨ c=d ∨ atomPairOrder lt d c := by
  rcases c with ⟨p,q⟩
  rcases d with ⟨p',q'⟩
  rcases atomShortlex_trichotomy lt htotal p p' with h | he | h
  · exact Or.inl (Or.inl h)
  · subst p'
    rcases atomShortlex_trichotomy lt htotal q q' with h | he | h
    · exact Or.inl (Or.inr ⟨rfl,h⟩)
    · exact Or.inr (Or.inl (by rw [he]))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))
  · exact Or.inr (Or.inr (Or.inl h))

end KuriyamaMathlib.BracketedDoubling
