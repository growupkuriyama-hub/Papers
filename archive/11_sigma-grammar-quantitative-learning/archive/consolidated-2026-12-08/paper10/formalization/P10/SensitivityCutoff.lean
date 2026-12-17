import P10.CappedSensitivity
import P10.RankDecision

namespace P10

section
variable {S : Signature.{0}} {A : Type} [Fintype A] [DecidableEq A]

def ExactSwitchWeight (a : Algebra S A) (s : SwitchSummary A) (n : Nat) : Prop :=
  ∃ (H : Type) (c : LinearContext S H) (p p' : H → A),
    (∀ i, NonleafValues a (p i)) ∧ (∀ i, NonleafValues a (p' i)) ∧
    c.switchSummary a p p' = s ∧ Nat.card H = n

noncomputable def switchMax (a : Algebra S A) (U : Nat) (s : SwitchSummary A) : Nat :=
  open Classical in ((Finset.range (U+1)).filter (ExactSwitchWeight a s)).sup id

theorem exactSwitchWeight_of_fork (a : Algebra S A) (f : S.Symbol)
    (s : Fin (S.arity f) → SwitchSummary A) (n : Fin (S.arity f) → Nat)
    (h : ∀ i, ExactSwitchWeight a (s i) (n i)) :
    ExactSwitchWeight a (switchSummaryCombine a f s) (∑ i, n i) := by
  classical
  choose H c p p' hp hp' hS hN using h
  letI (i) := (c i).holeFintype
  refine ⟨Sigma H, .fork f c,fun i => p i.1 i.2,fun i => p' i.1 i.2,
    fun i => hp i.1 i.2,fun i => hp' i.1 i.2,?_,?_⟩
  · rw [LinearContext.switchSummary_fork]
    exact congrArg (switchSummaryCombine a f) (funext hS)
  · rw [Nat.card_sigma]
    exact Finset.sum_congr rfl (fun i _ => hN i)

omit [DecidableEq A] in
theorem switchMax_ge (a : Algebra S A) {U n : Nat} {s : SwitchSummary A}
    (h : ExactSwitchWeight a s n) (hn : n ≤ U) : n ≤ switchMax a U s := by
  classical
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)

omit [DecidableEq A] in
theorem switchMax_attained (a : Algebra S A) {U n : Nat} {s : SwitchSummary A}
    (h : ExactSwitchWeight a s n) (hn : n ≤ U) : ExactSwitchWeight a s (switchMax a U s) := by
  classical
  let F := (Finset.range (U+1)).filter (ExactSwitchWeight a s)
  have hnF : F.Nonempty := ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩⟩
  obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup F hnF id
  change switchMax a U s = x at he
  rw [he]
  exact (Finset.mem_filter.mp hx).2

omit [DecidableEq A] in
theorem exactSwitchWeight_bounded (a : Algebra S A) {U n : Nat} {s : SwitchSummary A}
    (hbound : CancellationBound a U) (hg : s.1 ∉ s.2) (h : ExactSwitchWeight a s n) :
    n ≤ U := by
  classical
  obtain ⟨H,c,p,p',hp,hp',rfl,rfl⟩ := h
  letI := c.holeFintype
  by_contra hc
  apply hbound H c p p' hp hp'
  · simpa [Nat.card_eq_fintype_card] using (show U ≤ Nat.card H by omega)
  · exact (c.full_iff_boolSensitive a p p').mpr ((c.boolSensitive_iff_summary a p p').mpr hg)

theorem switchMax_fork_ge_sum (a : Algebra S A) {U : Nat} (hbound : CancellationBound a U)
    (f : S.Symbol) (s : Fin (S.arity f) → SwitchSummary A) (n : Fin (S.arity f) → Nat)
    (hGood : ∀ i, (s i).1 ∉ (s i).2)
    (hRoot : (switchSummaryCombine a f s).1 ∉ (switchSummaryCombine a f s).2)
    (hReal : ∀ i, ExactSwitchWeight a (s i) (n i)) :
    ∑ i, switchMax a U (s i) ≤ switchMax a U (switchSummaryCombine a f s) := by
  have hh : ∀ i, ExactSwitchWeight a (s i) (switchMax a U (s i)) := fun i =>
    switchMax_attained a (hReal i) (exactSwitchWeight_bounded a hbound (hGood i) (hReal i))
  have hf := exactSwitchWeight_of_fork a f s _ hh
  exact switchMax_ge a hf (exactSwitchWeight_bounded a hbound hRoot hf)

end

theorem sum_le_pow_of_branch_rank {I : Type} [Fintype I] (r R : Nat) (hr : 1 ≤ r)
    (hm : Fintype.card I ≤ r) (n ρ : I → Nat) (hn : ∀ i, n i ≤ r^(ρ i))
    (hw : ∀ i, 0 < n i → ρ i ≤ R)
    (hs : ∀ i j, 0 < n i → 0 < n j → i ≠ j → ρ i < R) :
    ∑ i, n i ≤ r^R := by
  classical
  by_cases h : ∃ i, 0 < n i
  · obtain ⟨i,hi⟩ := h
    by_cases h₂ : ∃ j, 0 < n j ∧ j ≠ i
    · obtain ⟨j,hj,hji⟩ := h₂
      have hlt : ∀ k, 0 < n k → ρ k < R := by
        intro k hk
        by_cases hki : k = i
        · subst k
          exact hs i j hi hj hji.symm
        · exact hs k i hk hi hki
      have hR : 0 < R := (Nat.zero_le _).trans_lt (hlt i hi)
      have hb (k) : n k ≤ r^(R-1) := by
        by_cases hk : 0 < n k
        · have hh := hlt k hk
          exact (hn k).trans (Nat.pow_le_pow_right hr (by omega))
        · omega
      calc
        ∑ k, n k ≤ ∑ _ : I, r^(R-1) := Finset.sum_le_sum (fun k _ => hb k)
        _ = Fintype.card I * r^(R-1) := by simp
        _ ≤ r * r^(R-1) := Nat.mul_le_mul_right _ hm
        _ = r^R := by
          rw [← Nat.pow_succ']; congr 1; omega
    · rw [Finset.sum_eq_single i]
      · exact (hn i).trans (Nat.pow_le_pow_right hr (hw i hi))
      · intro k _ hki
        by_cases hk : n k = 0
        · exact hk
        · exact (h₂ ⟨k,Nat.pos_of_ne_zero hk,hki⟩).elim
      · simp
  · have hz : ∑ i, n i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Nat.eq_zero_of_not_pos (fun hpos => h ⟨i,hpos⟩)
    rw [hz]
    exact Nat.zero_le _


theorem LinearContext.holes_le_switchRank {S : Signature.{0}} {A : Type}
    [Fintype A] [DecidableEq A] (a : Algebra S A) {U : Nat} (hbound : CancellationBound a U)
    (r : Nat) (hr : 1 ≤ r) (hAr : ∀ f, S.arity f ≤ r)
    {H : Type} (c : LinearContext S H) (p p' : H → A)
    (hp : ∀ i, NonleafValues a (p i)) (hp' : ∀ i, NonleafValues a (p' i))
    (hs : c.BoolSensitive a p p') :
    Nat.card H ≤ r^(compactRank (switchMax a U) (c.switchSummary a p p')) := by
  classical
  induction c with
  | ground t => simp
  | hole => rw [Nat.card_eq_fintype_card,Fintype.card_punit]; exact Nat.one_le_pow _ _ hr
  | @fork f H cs ih =>
    letI (i) := (cs i).holeFintype
    let s (i : Fin (S.arity f)) :=
      (cs i).switchSummary a (fun j => p ⟨i,j⟩) (fun j => p' ⟨i,j⟩)
    let s0 := switchSummaryCombine a f s
    let n (i : Fin (S.arity f)) := Nat.card (H i)
    have hS : (LinearContext.fork f cs).switchSummary a p p' = s0 :=
      LinearContext.switchSummary_fork a f cs p p'
    have hg (i) := LinearContext.fork_sensitive_child a cs p p' hs i
    have hGood (i) : (s i).1 ∉ (s i).2 :=
      ((cs i).boolSensitive_iff_summary a _ _).mp (hg i)
    have hRoot : s0.1 ∉ s0.2 := hS ▸ ((LinearContext.fork f cs).boolSensitive_iff_summary a _ _).mp hs
    have hReal (i) : ExactSwitchWeight a (s i) (n i) :=
      ⟨H i,cs i,(fun j => p ⟨i,j⟩),(fun j => p' ⟨i,j⟩),fun j => hp ⟨i,j⟩,fun j => hp' ⟨i,j⟩,rfl,rfl⟩
    have hsum := switchMax_fork_ge_sum a hbound f s n hGood hRoot hReal
    have hone (i) : switchMax a U (s i) ≤ ∑ j, switchMax a U (s j) :=
      Finset.single_le_sum (f := fun j => switchMax a U (s j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have htwo (i j) (hj : 0 < n j) (hne : i ≠ j) : switchMax a U (s i) < switchMax a U s0 := by
      let w (i : Fin (S.arity f)) := switchMax a U (s i)
      have hwj : 0 < w j := hj.trans_le
        (switchMax_ge a (hReal j) (exactSwitchWeight_bounded a hbound (hGood j) (hReal j)))
      have he := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (S.arity f)))) w (Finset.mem_univ i)
      have hje : j ∈ (Finset.univ : Finset (Fin (S.arity f))).erase i :=
        Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
      have hle := Finset.single_le_sum (f := w) (fun j _ => Nat.zero_le _) hje
      change w i < switchMax a U s0
      change (∑ i, w i) ≤ switchMax a U s0 at hsum
      omega
    rw [hS,Nat.card_sigma]
    apply sum_le_pow_of_branch_rank r _ hr (by simpa using hAr f) n
      (fun i => compactRank (switchMax a U) (s i))
    · intro i
      exact ih i _ _ (fun j => hp ⟨i,j⟩) (fun j => hp' ⟨i,j⟩) (hg i)
    · intro i _
      exact compactRank_weak _ ((hone i).trans hsum)
    · intro i j _ hj hne
      exact compactRank_strict _ (htwo i j hj hne)

theorem cancellationBound_uniformCutoff {S : Signature.{0}} {A : Type}
    [Fintype A] [DecidableEq A] (a : Algebra S A) (r : Nat) (hr : 1 ≤ r)
    (hAr : ∀ f, S.arity f ≤ r) (hbounded : ∃ k, CancellationBound a k) :
    CancellationBound a (r^(Fintype.card (SwitchSummary A))+1) := by
  classical
  obtain ⟨U,hU⟩ := hbounded
  intro H hH hDE c p p' hp hp' hN hs
  have h := c.holes_le_switchRank a hU r hr hAr p p' hp hp'
    ((c.full_iff_boolSensitive a p p').mp hs)
  have hc := compactRank_lt_card (switchMax a U) (c.switchSummary a p p')
  have htotal := h.trans (Nat.pow_le_pow_right hr hc.le)
  rw [Nat.card_eq_fintype_card] at htotal
  omega


section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def cancellationSearchLimit (S : Signature.{0}) [Fintype S.Symbol] (A : Type) [Fintype A] : Nat :=
  (max 1 (Finset.univ.sup S.arity))^(Fintype.card A * 2^(Fintype.card A))+1

theorem cancellationBound_at_searchLimit (a : Algebra S A)
    (h : ∃ k, CancellationBound a k) : CancellationBound a (cancellationSearchLimit S A) := by
  have h0 : 1 ≤ max 1 (Finset.univ.sup S.arity) := le_max_left _ _
  have h1 : ∀ f, S.arity f ≤ max 1 (Finset.univ.sup S.arity) :=
    fun f => (Finset.le_sup (f := S.arity) (Finset.mem_univ f)).trans (le_max_right _ _)
  simpa [cancellationSearchLimit,Fintype.card_prod,Fintype.card_finset] using
    cancellationBound_uniformCutoff a _ h0 h1 h

def finiteCancellationCandidates (a : Algebra S A) : Finset Nat :=
  letI := cancellationBoundDecidable a
  (Finset.range (cancellationSearchLimit S A+1)).filter (fun k => 0 < k ∧ CancellationBound a k)

theorem mem_finiteCancellationCandidates (a : Algebra S A) (k : Nat) :
    k ∈ finiteCancellationCandidates a ↔ k ≤ cancellationSearchLimit S A ∧ 0 < k ∧ CancellationBound a k := by
  simp [finiteCancellationCandidates,Nat.lt_succ_iff]

def computeCancellationNumber (a : Algebra S A) : Option Nat :=
  let C := finiteCancellationCandidates a
  if h : C.Nonempty then some (C.min' h) else none

theorem computeCancellationNumber_none (a : Algebra S A) :
    computeCancellationNumber a = none ↔ ¬ ∃ k, CancellationBound a k := by
  dsimp only [computeCancellationNumber]
  split
  · rename_i h
    obtain ⟨k,hm⟩ := h
    have hv := (mem_finiteCancellationCandidates a k).mp hm
    simp [show ∃ k, CancellationBound a k from ⟨k,hv.2.2⟩]
  · rename_i he
    simp only [true_iff]
    intro h
    exact he ⟨cancellationSearchLimit S A,(mem_finiteCancellationCandidates a _).mpr
      ⟨le_rfl,by simp [cancellationSearchLimit],cancellationBound_at_searchLimit a h⟩⟩

theorem computeCancellationNumber_some (a : Algebra S A) (k : Nat) :
    computeCancellationNumber a = some k ↔
      0 < k ∧ CancellationBound a k ∧ ∀ j, 0 < j → CancellationBound a j → k ≤ j := by
  dsimp only [computeCancellationNumber]
  split
  · rename_i h
    let C := finiteCancellationCandidates a
    have hmem : C.min' h ∈ C := C.min'_mem _
    have hprop := (mem_finiteCancellationCandidates a _).mp hmem
    have hminimal (j : Nat) (hj : 0 < j) (hb : CancellationBound a j) : C.min' h ≤ j := by
      by_cases hjL : j ≤ cancellationSearchLimit S A
      · exact C.min'_le _ ((mem_finiteCancellationCandidates a _).mpr ⟨hjL,hj,hb⟩)
      · omega
    constructor
    · intro he
      have hk := Option.some.inj he
      exact hk ▸ ⟨hprop.2.1,hprop.2.2,hminimal⟩
    · rintro ⟨hk,hb,hkmin⟩
      exact congrArg some (le_antisymm (hminimal k hk hb) (hkmin _ hprop.2.1 hprop.2.2))
  · rename_i h
    constructor
    · simp
    · rintro ⟨_,hk,_⟩
      have hd := cancellationBound_at_searchLimit a ⟨k,hk⟩
      exact (h ⟨_,(mem_finiteCancellationCandidates a _).mpr
        ⟨le_rfl,by simp [cancellationSearchLimit],hd⟩⟩).elim

theorem computeCancellationNumber_eq_number (a : Algebra S A)
    (h : ∃ k, 1 ≤ k ∧ CancellationBound a k) :
    computeCancellationNumber a = some (cancellationNumber a h) := by
  have hs := cancellationNumber_spec a h
  exact (computeCancellationNumber_some a _).mpr
    ⟨hs.1,hs.2,fun _ hj hb => cancellationNumber_le a h hj hb⟩

end
end P10
