import KuriyamaMathlib.Families.SingletonKernels
import KuriyamaMathlib.Paper09.MarkedUpperBound

/-! Strong one-kernel presentation of H_n, and the untyped SPP
obtained by kernel reduction. Paper 09 prop:deletion-upper(c).
The Bool observation is the exact mark observation; transport to the
surjective semigroup typing is given by markTyping_fiber. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1

def markKernelWord {n : Nat} (A : MarkNT n) : Word Letter :=
  if A.2 then unaryWord (markLevel A) else cleanWord (markLevel A)

def markKernel {n : Nat} (A : MarkNT n) : Set (Word Letter) := {markKernelWord A}

theorem markKernel_hom {n : Nat} (A : MarkNT n) :
    markKernel A ⊆ fiber markObs (some A.2) := by
  intro w hw
  have he : w = markKernelWord A := hw
  subst w
  cases hb : A.2 with
  | false =>
    have hm : cleanWord (markLevel A) ∈ fullLanguage (markLevel A) ∩
        fiber markObs (some false) := by
      rw [unmarked_fiber]
      rfl
    simpa [markKernelWord,hb] using hm.2
  | true =>
    have hpos := markLevel_marked_pos A hb
    have hd : unaryWord (markLevel A) ∈ deletedLanguage (markLevel A) :=
      (deleted_iff_marked (unaryWord_mem _)).mpr (unaryWord_has_mark _ hpos)
    have hm : unaryWord (markLevel A) ∈ fullLanguage (markLevel A) ∩
        fiber markObs (some true) := by
      rw [marked_fiber]
      exact hd
    simpa [markKernelWord,hb] using hm.2

theorem markedGrammar_kernel_closure (k : Nat) (A : MarkNT (k+1)) :
    closure (deletedLanguage (k+1)) (markKernel A) =
      if A.2 then deletedLanguage (markLevel A) else fullLanguage (markLevel A) := by
  have hle := markLevel_le A
  cases hb : A.2 with
  | false =>
    have hlt := markLevel_unmarked_lt A hb
    let d := k+1-markLevel A-1
    have he : markLevel A+(d+1)=k+1 := by dsimp [d]; omega
    have h := clean_singleton_deleted_closure (markLevel A) d
    rw [he] at h
    simpa [markKernel,markKernelWord,hb] using h
  | true =>
    let d := k+1-markLevel A
    have he : markLevel A+d=k+1 := by dsimp [d]; omega
    have h := marked_singleton_deleted_closure (markLevel A) d (markLevel_marked_pos A hb)
    rw [he] at h
    simpa [markKernel,markKernelWord,hb] using h

theorem markedGrammar_typed_kernel_eq (k : Nat) (A : MarkNT (k+1)) :
    typedClosure (deletedLanguage (k+1)) (markKernel A) markObs (some A.2) =
      LeastClosedLanguage (markRules (k+1)) A := by
  unfold typedClosure
  rw [markedGrammar_kernel_closure,markRules_yield,markFamily_eq_fiber]
  cases hb : A.2 with
  | false => simp [hb]
  | true =>
    simp only [hb,if_true]
    rw [← marked_fiber (markLevel A)]
    ext w
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h,h.2⟩

theorem markedGrammar_strong_one_kernel (k : Nat) (A : MarkNT (k+1)) :
    TypedKernelGenerated (grammarLanguage (markRules (k+1)) {markedStart k})
      (LeastClosedLanguage (markRules (k+1)) A) markObs (some A.2) 1 := by
  rw [markRules_initial_language]
  refine ⟨{markKernelWord A},by simp,?_,?_⟩
  · simpa only [Finset.coe_singleton, markKernel] using markKernel_hom A
  · simpa only [Finset.coe_singleton, markKernel] using (markedGrammar_typed_kernel_eq k A).symm

theorem markedGrammar_untyped_kernel_spp (k : Nat) :
    SoundPrefixedPoint (markRules (k+1)) {markedStart k}
      (fun A => closure (grammarLanguage (markRules (k+1)) {markedStart k}) (markKernel A)) := by
  apply (typed_kernel_spp_iff (markRules (k+1)) {markedStart k}
    markObs (fun A => some A.2) markKernel (fun A => markKernel_hom A) (markRules_typed (k+1))).mp
  have he : (fun A => typedClosure (grammarLanguage (markRules (k+1)) {markedStart k})
      (markKernel A) markObs (some A.2)) = LeastClosedLanguage (markRules (k+1)) := by
    funext A
    rw [markRules_initial_language]
    exact markedGrammar_typed_kernel_eq k A
  rw [he]
  exact leastClosed_spp _ _

theorem markedGrammar_kernel_word_length (k : Nat) (A : MarkNT (k+1)) :
    (markKernelWord A).length ≤ max (3*2^k-2) (2*(k+1)+1) := by
  cases hb : A.2 with
  | true =>
    have h := markLevel_le A
    simp only [markKernelWord,hb,if_true,unaryWord_length]
    exact (by omega : 2*markLevel A+1 ≤ 2*(k+1)+1).trans (Nat.le_max_right _ _)
  | false =>
    have h := markLevel_unmarked_lt A hb
    have hpow : 2^(markLevel A) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have he : markKernelWord A = cleanWord (markLevel A) := by simp [markKernelWord,hb]
    rw [he,cleanWord_length]
    exact (by omega : 3*2^(markLevel A)-2 ≤ 3*2^k-2).trans (Nat.le_max_left _ _)

end KuriyamaMathlib.BracketedDoubling
