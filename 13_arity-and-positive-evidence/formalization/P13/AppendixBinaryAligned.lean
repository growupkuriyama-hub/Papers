import P13.AppendixAlignedBlocks
import P13.AppendixDeletingType

/-! Appendix A.6: the two-weight example has exactly M independently
chosen blocks. Its unmarked fibre has one word, of length K*M. -/
namespace P13.AppendixBinary
open P11 P11.FixedTyping P11.FixedTyping.NullableBinaryCFG
open P13.WeightedAlignment

def orSemigroup : Semigroup Bool where
  mul := (· || ·)
  mul_assoc := Bool.or_assoc

local instance : Semigroup Bool := orSemigroup

def observer : PosWord Bool→ₙ* Bool where
  toFun w := w.val.toList.any id
  map_mul' x y := by
    exact List.any_append

def weights (K : ℕ) : Bool→ℕ
  | false => 1
  | true => K

theorem weight_positive {K : ℕ} (hK : 0<K) (b : Bool) : 0<weights K b := by
  cases b <;> simp [weights,hK]

theorem weights_chain (K : ℕ) (a b : Bool) : weights K a∣weights K b ∨ weights K b∣weights K a := by
  cases a <;> cases b <;> simp [weights]

theorem max_flag {K : ℕ} (hk : 0<K) {w : List Bool} (h : w≠[]) :
    largest (weights K) w = if w.any id then K else 1 := by
  induction w with
  | nil => exact (h rfl).elim
  | cons a w ih =>
    by_cases he : w=[]
    · subst w; cases a <;> simp [largest,weights]
    · have hW := ih he
      cases a <;>
        change max (weights K _) (largest (weights K) w) = (if _ || w.any id then K else 1) <;>
        rw [hW] <;>
        cases w.any id <;> simp [weights,max_eq_left (Nat.succ_le_of_lt hk),max_eq_right (Nat.succ_le_of_lt hk)]

theorem binary_promised {K M : ℕ} (hK : 0<K) :
    SubOne (weightedLanguage (weights K) (K*M)) observer := by
  apply weighted_substitution (weights K) observer (weight_positive hK) (weights_chain K)
  intro x y h
  have hx : x.val.toList≠[] := fun h => x.property (FreeMonoid.toList.injective h)
  have hy : y.val.toList≠[] := fun h => y.property (FreeMonoid.toList.injective h)
  rw [max_flag hK hx,max_flag hK hy]
  exact congrArg (fun b => if b then K else 1) h

def blockSet (K : ℕ) (w : List Bool) : Prop := w=[true] ∨ w=List.replicate K false

def language (K M : ℕ) : Set (Word Bool) :=
  {w | ∃ x : List (List Bool), x.flatten=w.toList ∧ x.length=M ∧ ∀ y∈x,blockSet K y}

theorem all_false_list {w : List Bool} (h : true∉w) : w=List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | false =>
      change false::w=false::List.replicate w.length false
      rw [←ih (fun hw => h (List.mem_cons_of_mem _ hw))]
    | true => exact (h List.mem_cons_self).elim

theorem replicate_false_weight (K n : ℕ) :
    total (weights K) (List.replicate n false)=n := by simp [total,List.map_replicate,weights]

theorem replicate_false_aligned (K n b : ℕ) :
    Aligned (weights K) b (List.replicate n false) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih => exact ⟨one_dvd _,ih (b+1)⟩

theorem one_block {K : ℕ} (hK : 0<K) (w : List Bool) :
    (Aligned (weights K) 0 w ∧ total (weights K) w=K) ↔ blockSet K w := by
  constructor
  · rintro ⟨_,hW⟩
    by_cases hb : true∈w
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem hb
      rw [total_append] at hW
      change total (weights K) l + (K+total (weights K) r)=K at hW
      have empty_piece {u : List Bool} (hU : total (weights K) u=0) : u=[] := by
        by_contra h
        have hP := positive_total _ (weight_positive hK) h
        omega
      rw [empty_piece (by omega : total (weights K) l=0),empty_piece (by omega : total (weights K) r=0)]
      exact .inl rfl
    · have hh := all_false_list hb
      have hSize := congrArg (total (weights K)) hh
      rw [replicate_false_weight,hW] at hSize
      exact .inr (hh.trans (hSize.symm ▸ rfl))
  · rintro (rfl|rfl)
    · exact ⟨⟨dvd_zero _,trivial⟩,by simp [total,weights]⟩
    · exact ⟨replicate_false_aligned K K 0,replicate_false_weight K K⟩

theorem language_aligned {K : ℕ} (hK : 0<K) (M : ℕ) :
    language K M=weightedLanguage (weights K) (K*M) := by
  ext w
  change (∃ x : List (List Bool), x.flatten=w.toList ∧ x.length=M ∧ ∀ y∈x,blockSet K y) ↔
    total (weights K) w.toList=K*M ∧ Aligned (weights K) 0 w.toList
  have hDiv : ∀ a∈w.toList,weights K a∣K := by intro a _; cases a <;> simp [weights]
  rw [and_comm,fixed_blocks _ (weight_positive hK) K hDiv M]
  simp only [one_block hK]

theorem language_promised {K : ℕ} (hK : 0<K) (M : ℕ) : SubOne (language K M) observer := by
  rw [language_aligned hK M]
  exact binary_promised hK

def pure (K M : ℕ) : Word Bool := FreeMonoid.ofList (List.replicate (K*M) false)

theorem pure_target {K : ℕ} (hK : 0<K) (M : ℕ) : pure K M∈language K M := by
  rw [language_aligned hK M]
  exact ⟨replicate_false_weight K (K*M),replicate_false_aligned K (K*M) 0⟩

theorem pure_length (K M : ℕ) : (pure K M).length=K*M := List.length_replicate

theorem unique_pure {K : ℕ} (hK : 0<K) (M : ℕ) {w : PosWord Bool}
    (hw : w.val∈language K M) (hB : observer w=false) : w.val=pure K M := by
  have hNo : true∉w.val.toList := by
    intro hh
    have hYes : w.val.toList.any id=true := List.any_eq_true.mpr ⟨true,hh,rfl⟩
    exact Bool.false_ne_true (hB.symm.trans hYes)
  have hL := all_false_list hNo
  rw [language_aligned hK M] at hw
  have hh := congrArg (total (weights K)) hL
  rw [replicate_false_weight,hw.1] at hh
  exact FreeMonoid.toList.injective (by simpa only [pure,FreeMonoid.toList_ofList,hh] using hL)

def purePositive {K M : ℕ} (hK : 0<K) (hM : 0<M) : PosWord Bool :=
  ⟨pure K M,fun h => by
    have hL := congrArg FreeMonoid.length h
    rw [pure_length,FreeMonoid.length_one] at hL
    exact (Nat.ne_of_gt (Nat.mul_pos hK hM)) hL⟩

theorem pure_type {K M : ℕ} (hK : 0<K) (hM : 0<M) :
    observer (purePositive hK hM)=false := by
  change (List.replicate (K*M) false).any id=false
  simp

theorem indispensable_native {K M : ℕ} (hK : 0<K) (hM : 0<M) {F : Finset (Word Bool)}
    (h : Characteristic (extendTyping observer) (language K M) F) : pure K M∈F := by
  obtain ⟨w,hw,ht⟩ := P13.DeleteOutputType.rec_must_see observer (language K M) false
    (language_promised hK M) ⟨purePositive hK hM,pure_target hK M,pure_type hK hM⟩ F h
  rwa [unique_pure hK M (h.1 hw) ht] at hw

end P13.AppendixBinary
