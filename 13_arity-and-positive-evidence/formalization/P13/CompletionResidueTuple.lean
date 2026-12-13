import P13.CompletionRunTapePlan
import P13.MCFGRecordCount

/-! One residue coordinate per actual component, even when the
run order is not the component numbering order. -/
namespace P13.Completion

open P11.FixedTyping P13.MCFG P13.MCFG.TreeFrame
variable {A : Type*} {d : ℕ}

private theorem hole_mem_of_retained {rs : List (Retained A d)} {i : Fin d} {v : PosWord A}
    (h : Retained.component i v∈rs) :
    i∈((rs.map Retained.token).filterMap fun z => match z with
      | .letter _ => none | .hole j => some j) :=
  List.mem_filterMap.mpr ⟨.hole i,List.mem_map.mpr ⟨_,h,rfl⟩,rfl⟩

private theorem none_of_zero_count {rs : List (Retained A d)} {i : Fin d}
    (h : holeCount i (rs.map Retained.token)=0) :
    ∀ v, Retained.component i v∉rs := by
  intro v hm
  exact List.count_eq_zero.mp h (hole_mem_of_retained hm)

theorem Retained.one_value {rs : List (Retained A d)} {i : Fin d}
    (h : holeCount i (rs.map Retained.token)=1) :
    ∃! v, Retained.component i v∈rs := by
  induction rs with
  | nil => simp [holeCount] at h
  | cons r rs ih =>
    cases r with
    | letter a =>
      have he : holeCount i (rs.map Retained.token)=1 := h
      obtain ⟨v,hv,hu⟩ := ih he
      refine ⟨v,List.mem_cons_of_mem _ hv,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with hw | hw
      · cases hw
      · exact hu w hw
    | component j w =>
      by_cases he : j=i
      · subst j
        have hz : holeCount i (rs.map Retained.token)=0 := by
          change List.count i (i::((rs.map Retained.token).filterMap fun z => match z with
            | .letter _ => none | .hole k => some k))=1 at h
          simp only [List.count_cons_self] at h
          change List.count i ((rs.map Retained.token).filterMap fun z => match z with
            | .letter _ => none | .hole k => some k)=0
          omega
        refine ⟨w,List.mem_cons_self,?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with hv | hv
        · exact (Retained.component.inj hv).2
        · exact (none_of_zero_count hz v hv).elim
      · have h₁ : holeCount i (rs.map Retained.token)=1 := by
          change List.count i (j::((rs.map Retained.token).filterMap fun z => match z with
            | .letter _ => none | .hole k => some k))=1 at h
          simpa only [List.count_cons,beq_iff_eq,he,if_false,zero_add,add_zero] using h
        obtain ⟨v,hv,hu⟩ := ih h₁
        refine ⟨v,List.mem_cons_of_mem _ hv,?_⟩
        intro u hu'
        rcases List.mem_cons.mp hu' with hu' | hu'
        · exact (he (Retained.component.inj hu').1.symm).elim
        · exact hu u hu'

/-- The residues can be assembled without reference to a grammar
nonterminal name or to the slot containing the run: the component
index is the common key. The same tuple spells any subrow whose
retained cells belong to this tape. -/
theorem retained_tuple (rs : List (Retained A d))
    (h : ∀ i, holeCount i (rs.map Retained.token)=1) :
    ∃ ys : Tuple A d, (∀ i, Retained.component i (ys i)∈rs) ∧
      ∀ qs : List (Retained A d), (∀ q∈qs, q∈rs) →
        spelling ys (qs.map Retained.token)=(qs.map Retained.word).prod := by
  classical
  let ys : Tuple A d := fun j => Classical.choose (Retained.one_value (h j))
  have hm : ∀ i, Retained.component i (ys i)∈rs := fun i =>
    (Classical.choose_spec (Retained.one_value (h i))).1
  have hu : ∀ i v, Retained.component i v∈rs → v=ys i := fun i =>
    (Classical.choose_spec (Retained.one_value (h i))).2
  refine ⟨ys,hm,?_⟩
  intro qs hs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have ht := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    change (q.token.at ys)*spelling ys (qs.map Retained.token)=q.word*(qs.map Retained.word).prod
    rw [ht]
    cases q with
    | letter a => rfl
    | component i v =>
      have hv := hu i v (hs _ List.mem_cons_self)
      rw [hv]
      rfl


/-- Bounds verified separately on each token row become the one
tuple bound needed for the number of residue records. The sum
uses each component exactly once, not once per touched run. -/
theorem bounded_retained_tuple {x y : Tuple A d} (F : SpanFilling x y)
    (rs : List (Retained A d)) (D M : ℕ)
    (h : ∀ i, holeCount i (rs.map Retained.token)=1)
    (bounded : ∀ q∈rs, q.bounded D F) (mass : (∑ i, spanMass (F.spans i))≤M) :
    ∃ ys : Tuple A d,
      (∑ i, (ys i).val.length)≤M+3*D*(M+d) ∧
      ∀ qs : List (Retained A d), (∀ q∈qs, q∈rs) →
        spelling ys (qs.map Retained.token)=(qs.map Retained.word).prod := by
  obtain ⟨ys,hm,hw⟩ := retained_tuple rs h
  refine ⟨ys,?_,hw⟩
  calc
    (∑ i, (ys i).val.length) ≤ ∑ i, (spanMass (F.spans i)+3*D*(spanMass (F.spans i)+1)) :=
      Finset.sum_le_sum fun i _ => bounded (.component i (ys i)) (hm i)
    _ = (∑ i, spanMass (F.spans i))+3*D*((∑ i, spanMass (F.spans i))+d) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib]
      simp
    _ ≤ _ :=
      Nat.add_le_add mass (Nat.mul_le_mul_left _ (Nat.add_le_add_right mass d))


section RecordCode
open P13.MCFG.Record
variable {S T : Type*} [Semigroup S] [Semigroup T]
variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]

/-- An actual tuple of bounded residues is a finite record in the
precise codomain of the savings-counting argument. -/
def normalizedCode (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (ys : Tuple A d)
    {P : ℕ} (h : ∀ i, (ys i).val.length≤P) :
    Fin d → ResidueCode A (blockLength A (S×T)) (Fintype.card A^(blockLength A (S×T))) P :=
  fun i => ⟨(normalRecord s t ys i).val,by
    refine ⟨?_,Collect.normalize_one_power (joint s t) (ys i).val⟩
    change (Collect.normalize (joint s t) (ys i).val).length≤P
    rw [←(Collect.normalize_sound (joint s t) (ys i).val).length_eq]
    exact h i⟩

theorem normalizedCode_eq_iff (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    {P : ℕ} (x y : Tuple A d) (hx : ∀ i, (x i).val.length≤P) (hy : ∀ i, (y i).val.length≤P) :
    normalizedCode s t x hx=normalizedCode s t y hy ↔ normalRecord s t x=normalRecord s t y := by
  constructor
  · intro h
    funext i
    have he := congrArg (fun z => z.val) (congrFun h i)
    exact Subtype.ext he
  · intro h
    funext i
    have he := congrArg (fun z => z.val) (congrFun h i)
    exact Subtype.ext he

end RecordCode

theorem headIds_append (p q : List (Token A d)) :
    headIds (p++q)=headIds p++headIds q := by
  induction p with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [List.cons_append,headIds,ih]

theorem length_headIds_eq (p : List (Token A d)) :
    (headIds p).length=∑ i, holeCount i p := by
  induction p with
  | nil => simp [headIds,holeCount]
  | cons p ps ih =>
    cases p with
    | letter c => exact ih
    | hole j =>
      have he (i : Fin d) : holeCount i (Token.hole j::ps) =
          (if j=i then 1 else 0) + holeCount i ps := by
        by_cases h : j=i
        · subst j
          simp [holeCount,List.count_cons,Nat.add_comm]
        · simp [holeCount,List.count_cons,h]
      simp only [headIds,List.length_cons,he,Finset.sum_add_distrib,ih]
      have hOne : (∑ i : Fin d, (if j=i then 1 else 0 : ℕ))=1 := by simp [eq_comm]
      rw [hOne,Nat.add_comm]

def touchedCount (rows : List (List (Token A d))) : ℕ :=
  (rows.filter fun row => !(headIds row).isEmpty).length

/-- Each selected run contains a component, and each component
is counted at its original address exactly once. Hence the
number of touched rows is at most the subtree fan-out. -/
theorem touched_count_le (rows : List (List (Token A d)))
    (once : ∀ i, holeCount i rows.flatten=1) : touchedCount rows≤d := by
  have hN := length_headIds_eq rows.flatten
  simp only [once,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one] at hN
  suffices h : touchedCount rows≤(headIds rows.flatten).length by exact h.trans_eq hN
  clear once hN
  induction rows with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    simp only [touchedCount,List.filter_cons,List.flatten_cons,headIds_append,List.length_append]
      at ih ⊢
    cases h : headIds q with
    | nil => simp [h,ih]
    | cons a hs => simp only [List.isEmpty_cons,Bool.not_false,if_true,List.length_cons]; omega

end P13.Completion
