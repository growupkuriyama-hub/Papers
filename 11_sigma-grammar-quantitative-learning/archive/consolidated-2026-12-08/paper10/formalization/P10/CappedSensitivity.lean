import P10.GeneralSwitchSummary
import P10.CancellativeLayer

namespace P10

def capHoles (k n : Nat) : Fin (k+1) := ⟨min k n,by omega⟩

theorem capHoles_sum {I : Type} [Fintype I] (k : Nat) (v : I → Nat) :
    capHoles k (∑ i, (capHoles k (v i)).val) = capHoles k (∑ i, v i) := by
  classical
  apply Fin.ext
  change min k (∑ i, min k (v i)) = min k (∑ i, v i)
  by_cases h : ∃ i, k ≤ v i
  · obtain ⟨i,hi⟩ := h
    have hl := Finset.single_le_sum (f := fun j => min k (v j))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hr := Finset.single_le_sum (f := v)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    change min k (v i) ≤ (∑ j, min k (v j)) at hl
    rw [min_eq_left hi] at hl
    rw [min_eq_left hl,min_eq_left (hi.trans hr)]
  · push_neg at h
    simp only [min_eq_right (h _).le]

theorem capHoles_eq_top (k n : Nat) : capHoles k n = capHoles k k ↔ k ≤ n := by
  simp [Fin.ext_iff,capHoles,min_eq_left_iff]

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

abbrev CappedSwitchState (A : Type) (k : Nat) := SwitchSummary A × Fin (k+1)

def cappedFixed (k : Nat) (x : A) : CappedSwitchState A k :=
  ((x,∅),capHoles k 0)

def cappedHole (k : Nat) (x y : A) : CappedSwitchState A k :=
  ((x,{y}),capHoles k 1)

def cappedSwitchAlgebra (a : Algebra S A) (k : Nat) : Algebra S (CappedSwitchState A k) where
  op f v := (switchSummaryCombine a f (fun i => (v i).1),capHoles k (∑ i, (v i).2.val))

def cappedSeeds (a : Algebra S A) (k : Nat) : Finset (CappedSwitchState A k) :=
  (finiteGround a).image (cappedFixed k) ∪
  ((finiteNonleaf a) ×ˢ (finiteNonleaf a)).image (fun xy => cappedHole k xy.1 xy.2)

def cappedSwitchStep (a : Algebra S A) (k : Nat) (s : Finset (CappedSwitchState A k)) :
    Finset (CappedSwitchState A k) :=
  s ∪ operationValues (cappedSwitchAlgebra a k) s

def finiteCappedSwitches (a : Algebra S A) (k : Nat) : Finset (CappedSwitchState A k) :=
  inflationStage (cappedSwitchStep a k) (cappedSeeds a k) (Fintype.card (CappedSwitchState A k))

theorem cappedSeeds_subset (a : Algebra S A) (k : Nat) :
    cappedSeeds a k ⊆ finiteCappedSwitches a k := by
  unfold finiteCappedSwitches
  generalize Fintype.card (CappedSwitchState A k) = n
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun _ h => Finset.mem_union_left _ (ih h)

theorem finiteCappedSwitches_closed (a : Algebra S A) (k : Nat) (f : S.Symbol)
    (v : Fin (S.arity f) → CappedSwitchState A k) (hv : ∀ i, v i ∈ finiteCappedSwitches a k) :
    (cappedSwitchAlgebra a k).op f v ∈ finiteCappedSwitches a k := by
  have hf := inflationStage_fixed (cappedSwitchStep a k) (cappedSeeds a k)
    (fun s => show s ⊆ s ∪ _ from Finset.subset_union_left)
  unfold finiteCappedSwitches
  rw [hf]
  exact Finset.mem_union_right _
    ((mem_operationValues _ _ _).mpr ⟨f,v,hv,rfl⟩)

noncomputable def LinearContext.cappedState {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (k : Nat) (p p' : H → A) : CappedSwitchState A k :=
  (c.switchSummary a p p',capHoles k (Nat.card H))

def CappedRealized (a : Algebra S A) (k : Nat) (s : CappedSwitchState A k) : Prop :=
  ∃ (H : Type) (c : LinearContext S H) (p p' : H → A),
    (∀ i, NonleafValues a (p i)) ∧ (∀ i, NonleafValues a (p' i)) ∧
    c.cappedState a k p p' = s

theorem seedCappedRealized (a : Algebra S A) (k : Nat) (s : CappedSwitchState A k)
    (hs : s ∈ cappedSeeds a k) : CappedRealized a k s := by
  simp only [cappedSeeds,Finset.mem_union,Finset.mem_image,Finset.mem_product,Prod.exists] at hs
  rcases hs with ⟨x,hx,rfl⟩ | ⟨x,y,⟨hx,hy⟩,rfl⟩
  · obtain ⟨t,ht⟩ := (mem_finiteGround a x).mp hx
    refine ⟨PEmpty,.ground t,PEmpty.elim,PEmpty.elim,?_,?_,?_⟩
    · exact fun i => PEmpty.elim i
    · exact fun i => PEmpty.elim i
    · simp [LinearContext.cappedState,LinearContext.switchSummary_ground,cappedFixed,ht]
  · refine ⟨PUnit,.hole,fun _ => x,fun _ => y,?_,?_,?_⟩
    · exact fun _ => (mem_finiteNonleaf a x).mp hx
    · exact fun _ => (mem_finiteNonleaf a y).mp hy
    · simp [LinearContext.cappedState,LinearContext.switchSummary_hole,cappedHole]

omit [Fintype S.Symbol] in
theorem forkCappedRealized (a : Algebra S A) (k : Nat) (f : S.Symbol)
    (v : Fin (S.arity f) → CappedSwitchState A k) (hv : ∀ i, CappedRealized a k (v i)) :
    CappedRealized a k ((cappedSwitchAlgebra a k).op f v) := by
  classical
  choose H c p p' hp hp' he using hv
  letI (i) : Fintype (H i) := (c i).holeFintype
  let P : Sigma H → A := fun i => p i.1 i.2
  let P' : Sigma H → A := fun i => p' i.1 i.2
  refine ⟨Sigma H,.fork f c,P,P',fun i => hp i.1 i.2,fun i => hp' i.1 i.2,?_⟩
  have h₁ i := congrArg Prod.fst (he i)
  have h₂ i := congrArg Prod.snd (he i)
  apply Prod.ext
  · change (LinearContext.fork f c).switchSummary a P P' = switchSummaryCombine a f (fun i => (v i).1)
    rw [LinearContext.switchSummary_fork]
    congr 1
    exact funext h₁
  · change capHoles k (Nat.card (Sigma H)) = capHoles k (∑ i, (v i).2.val)
    rw [Nat.card_sigma, ←capHoles_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => congrArg Fin.val (h₂ i))

theorem finiteCappedSwitches_sound_at (a : Algebra S A) (k n : Nat) (s : CappedSwitchState A k)
    (hs : s ∈ inflationStage (cappedSwitchStep a k) (cappedSeeds a k) n) :
    CappedRealized a k s := by
  induction n generalizing s with
  | zero => exact seedCappedRealized a k s hs
  | succ n ih =>
    rcases Finset.mem_union.mp hs with h | h
    · exact ih _ h
    · obtain ⟨f,v,hv,rfl⟩ := (mem_operationValues _ _ _).mp h
      exact forkCappedRealized a k f v (fun i => ih _ (hv i))

theorem LinearContext.cappedState_mem {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (k : Nat) (p p' : H → A)
    (hp : ∀ i, NonleafValues a (p i)) (hp' : ∀ i, NonleafValues a (p' i)) :
    c.cappedState a k p p' ∈ finiteCappedSwitches a k := by
  induction c with
  | ground t =>
    apply cappedSeeds_subset
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨t.eval a,(mem_finiteGround _ _).mpr ⟨t,rfl⟩,
      by simp [LinearContext.cappedState,LinearContext.switchSummary_ground,cappedFixed]⟩
  | hole =>
    apply cappedSeeds_subset
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr
      ⟨(p PUnit.unit,p' PUnit.unit),Finset.mem_product.mpr
        ⟨(mem_finiteNonleaf _ _).mpr (hp _),(mem_finiteNonleaf _ _).mpr (hp' _)⟩,
        by simp [LinearContext.cappedState,LinearContext.switchSummary_hole,cappedHole]⟩
  | @fork f H cs ih =>
    classical
    letI (i : Fin (S.arity f)) : Fintype (H i) := (cs i).holeFintype
    let v i := (cs i).cappedState a k (fun j => p ⟨i,j⟩) (fun j => p' ⟨i,j⟩)
    have h : (LinearContext.fork f cs).cappedState a k p p' = (cappedSwitchAlgebra a k).op f v := by
      apply Prod.ext
      · exact LinearContext.switchSummary_fork a f cs p p'
      · change capHoles k (Nat.card (Sigma H)) = capHoles k (∑ i, (v i).2.val)
        rw [Nat.card_sigma]
        exact (capHoles_sum k _).symm
    rw [h]
    exact finiteCappedSwitches_closed a k f v
      (fun i => ih i _ _ (fun j => hp ⟨i,j⟩) (fun j => hp' ⟨i,j⟩))

theorem mem_finiteCappedSwitches (a : Algebra S A) (k : Nat) (s : CappedSwitchState A k) :
    s ∈ finiteCappedSwitches a k ↔ CappedRealized a k s := by
  constructor
  · exact finiteCappedSwitches_sound_at a k _ s
  · rintro ⟨H,c,p,p',hp,hp',rfl⟩
    exact c.cappedState_mem a k p p' hp hp'

theorem cancellationBound_iff_capSearch (a : Algebra S A) (k : Nat) :
    CancellationBound a k ↔ ∀ s ∈ finiteCappedSwitches a k,
      s.2 = capHoles k k → s.1.1 ∈ s.1.2 := by
  classical
  constructor
  · intro h s hs hk
    obtain ⟨H,c,p,p',hp,hp',rfl⟩ := (mem_finiteCappedSwitches a k s).mp hs
    letI := c.holeFintype
    by_contra hne
    have hf := (c.boolSensitive_iff_summary a p p').mpr hne
    exact h H c p p' hp hp' (by simpa [LinearContext.cappedState,Nat.card_eq_fintype_card] using (capHoles_eq_top k _).mp hk)
      ((c.full_iff_boolSensitive a p p').mpr hf)
  · intro h H hH hDE c p p' hp hp' hk hfull
    have hs := h _ (c.cappedState_mem a k p p' hp hp') ((capHoles_eq_top k _).mpr (by simpa [Nat.card_eq_fintype_card] using hk))
    exact (c.boolSensitive_iff_summary a p p').mp ((c.full_iff_boolSensitive a p p').mp hfull) hs

def cancellationBoundDecidable (a : Algebra S A) (k : Nat) :
    Decidable (CancellationBound a k) := by
  haveI : Decidable (∀ s ∈ finiteCappedSwitches a k, s.2 = capHoles k k → s.1.1 ∈ s.1.2) :=
    inferInstance
  exact decidable_of_iff _ (cancellationBound_iff_capSearch a k).symm

end
end P10
