import P11.LocalPeriodAlignedInterior
import P11.LocalPeriodCutTags
import P11.InterchangeRecordCount
import P11.LocalPeriodDistanceCodes
import P11.LocalPeriodExchange
import P11.LocalPeriodSignedSums

/-! The exact one-third/two-thirds cut and the periodicity
obstruction of an exchange. No absolute cut lengths are part of
the matching-record hypothesis. -/

namespace P11.FixedTyping.Interchange.Literal.GrammarCut

open BinaryCFG

variable {N A I : Type*} {G : BinaryCFG N A} {X : N} {word : I → List A}

/-- A genuine parse of 3t marked codes has an interchange
subtree retaining at least t whole codes and at most 2t. -/
theorem exists_three_way_cut (l r : List A) (xs : List I) (p : Parse G X)
    (h : p.yield=l++render word xs++r)
    (hp : ∀ i∈xs, 0<(word i).length) {t : ℕ} (ht : 0<t)
    (hn : xs.length=3*t) :
    ∃ (Y : N) (u v : ℕ) (c : Data G X word l r xs Y u v),
      t≤c.cut.body.mid.length ∧ c.cut.body.mid.length≤2*t := by
  let m := marks word l.length xs
  have hc : m.card=3*t := (marks_card _ _ hp).trans hn
  have hf : ∀ j∈m, j<p.yield.length := by
    intro j hj
    have h' := marks_upper _ _ hp hj
    rw [h]
    simp only [List.length_append]
    omega
  obtain ⟨Y,q,c,he,he',hl,hh⟩ := p.balanced_interchange_cut m (by omega) hf
  let u := c.prefixWord.length
  let v := u+q.yield.length
  have hv : v≤l.length+(render word xs).length+r.length := by
    have hh := congrArg List.length (h.symm.trans he')
    simp only [List.length_append] at hh
    dsimp only [u,v]
    omega
  have hmark : ∃ j∈m, u≤j ∧ j<v := by
    have hx : 0<(intervalMarks m u q.yield.length).card := by dsimp only [u]; omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hx
    exact ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  let d := paddedSpan word l r xs u v hp hv hmark
  have ha := d.count hp
  have heq : v-u=q.yield.length := Nat.add_sub_cancel_left u _
  rw [heq] at ha
  have hr : (piece d.body.right).length≤1 := by
    cases d.body.right with
    | none => exact Nat.zero_le _
    | some z => rcases z with ⟨i,n⟩; exact Nat.le_refl _
  change (intervalMarks m c.prefixWord.length q.yield.length).card=_ at ha
  refine ⟨Y,u,v,⟨q,c,d,he ▸ h,rfl,rfl⟩,?_,?_⟩
  · change t ≤ d.body.mid.length
    omega
  · change d.body.mid.length ≤ 2*t
    omega

end P11.FixedTyping.Interchange.Literal.GrammarCut

namespace P11.FixedTyping.LocalPeriod

open CodeWeights

variable {W M : Type*} [Monoid W] [Monoid M]
variable {L : Set W} {s : W →* M} {a z : W}

/-- Absence of a small intrinsic period rules out a nonzero small
difference between accepted total values, if both code products
have a positive exponent. -/
theorem equal_totals_of_exchange
    (subst : ∀ {x y : W}, x≠1 → y≠1 → s x=s y →
      CommonContext L x y → WordDist L x y)
    (he : s a*s a=s a) (ha : a≠1) (hp : ∀ i > 0, a^i≠1)
    {R D V V' : ℕ} (hD : D < V) (hD' : D < V')
    (hsmall : ∀ i, 0 < i → i < R → ¬WordDist L a (a^(1+i)))
    (hd : max V V'-min V V' < R) {l r : W}
    (hV : l*(a^(V-D)*z)*r ∈ L) (hV' : l*(a^(V'-D)*z)*r ∈ L) : V=V' := by
  rcases lt_trichotomy V V' with hlt | heq | hlt
  · have hperiod := power_test_of_positive_context subst he ha
      (i:=V-D) (j:=V'-D) (by omega) (by omega) (hp _ (by omega)) hV hV'
    rw [max_eq_right hlt.le,min_eq_left hlt.le] at hd
    exact (hsmall _ (by omega) (by omega) hperiod).elim
  · exact heq
  · have hperiod := power_test_of_positive_context subst he ha
      (i:=V'-D) (j:=V-D) (by omega) (by omega) (hp _ (by omega)) hV' hV
    rw [max_eq_left hlt.le,min_eq_right hlt.le] at hd
    exact (hsmall _ (by omega) (by omega) hperiod).elim

/-- Equal compact records can only exchange equal subsets, once
their interval exchange produces the stated literal accepted
product. The untouched code makes the new exponent positive. -/
theorem exchange_mask_eq
    (subst : ∀ {x y : W}, x≠1 → y≠1 → s x=s y →
      CommonContext L x y → WordDist L x y)
    (he : s a*s a=s a) (ha : a≠1) (hp : ∀ i > 0, a^i≠1)
    {R D V : ℕ} (hVR : V < R)
    (hsmall : ∀ i, 0 < i → i < R → ¬WordDist L a (a^(1+i)))
    {xs : List ℕ} (hDiss : DistinctSums xs)
    (hsize : xs.sum≤V) {bs cs : List Bool} (hb : bs.length=xs.length) (hc : cs.length=xs.length)
    (hleftover : D < V-selectedSum xs bs) {l r : W}
    (hV : l*(a^(V-D)*z)*r ∈ L)
    (hx : l*(a^(V-selectedSum xs bs+selectedSum xs cs-D)*z)*r ∈ L) :
    bs=cs := by
  let u := selectedSum xs bs
  let v := selectedSum xs cs
  let Z := V-u+v
  have hu : u≤V := (selectedSum_le xs bs).trans hsize
  have hv : v≤V := (selectedSum_le xs cs).trans hsize
  have hdiff : max V Z-min V Z < R := by dsimp only [Z]; omega
  have hZ := equal_totals_of_exchange subst he ha hp
    (V:=V) (V':=Z) (by omega) (by dsimp only [Z]; omega) hsmall hdiff hV hx
  apply hDiss bs cs hb hc
  change u=v
  dsimp only [Z] at hZ
  omega

end P11.FixedTyping.LocalPeriod

namespace P11.FixedTyping.Interchange.Literal.GrammarCut

variable {N I : Type*} [Fintype N] [DecidableEq I]

omit [DecidableEq I] in
private theorem outside_perm_after_exchange {xs ys zs l m r l' m' r' : List I}
    (hy : ys.Perm xs) (hz : zs.Perm xs) (he : ys=l++m++r) (he' : zs=l'++m'++r')
    (hm : m.Perm m') : (l++r).Perm (l'++r') := by
  have hmove (l m r : List I) : (m++(l++r)).Perm (l++m++r) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right r
  have h := hy.trans hz.symm
  rw [he,he'] at h
  have h' := (hmove l m r).trans (h.trans (hmove l' m' r').symm)
  apply (List.perm_append_left_iff m').mp
  exact (hm.symm.append_right (l++r)).trans h'

/-- Instantiate the general consecutive-block count for compact
records. Only one premise depends on the geometry and arithmetic of
a real exchange: the inside list of equal records is fixed up to
permutation. The exterior permutation then follows by cancellation
of lists of indices, not by cancellation of language equivalence. -/
theorem compact_counting_reduction {m E C : ℕ} (xs : List I) (hN : xs.Nodup)
    (stamp : List I → N×BoundedCutTag m E C×BoundedCutTag m E C)
    (cut : List I → List I×List I×List I) (t : ℕ)
    (hcut : ∀ ys, ys.Perm xs →
      ys=(cut ys).1++(cut ys).2.1++(cut ys).2.2 ∧
        t≤(cut ys).2.1.length ∧ t≤xs.length-(cut ys).2.1.length)
    (hsame : ∀ ys zs, ys.Perm xs → zs.Perm xs → stamp ys=stamp zs →
      (cut ys).2.1.Perm (cut zs).2.1) :
    xs.length.choose t ≤ (Fintype.card N*(E+m*C+1)^2)*(xs.length+1) := by
  classical
  have hr := P11.FixedTyping.Interchange.record_count xs hN stamp t (by
    intro k hk
    obtain ⟨ys,hy,hk'⟩ := Finset.mem_image.mp hk
    have hys := List.mem_permutations.mp (List.mem_toFinset.mp hy)
    let c := cut ys
    obtain ⟨he,h₁,h₂⟩ := hcut ys hys
    have he' := congrArg List.length he
    simp only [List.length_append,hys.length_eq] at he'
    refine ⟨c.2.1,c.1++c.2.2,?_,h₁,?_,?_⟩
    · simp only [c,List.length_append]; omega
    · simp only [c,List.length_append]; omega
    · intro zs hz hz'
      have hzs := List.mem_permutations.mp (List.mem_toFinset.mp hz)
      obtain ⟨hzs',_,_⟩ := hcut zs hzs
      have hm := hsame zs ys hzs hys (hz'.trans hk'.symm)
      exact ⟨(cut zs).1,(cut zs).2.1,(cut zs).2.2,hzs',hm,
        outside_perm_after_exchange hzs hys hzs' he hm⟩)
  have hcap : (xs.permutations.toFinset.image stamp).card≤
      Fintype.card N*(E+m*C+1)^2 := by
    rw [← compact_record_card (N:=N) m E C]
    exact Finset.card_le_univ _
  exact hr.trans (Nat.mul_le_mul_right _ hcap)

end P11.FixedTyping.Interchange.Literal.GrammarCut
