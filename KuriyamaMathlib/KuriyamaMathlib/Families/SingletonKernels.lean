import KuriyamaMathlib.Families.TreeSlots
import KuriyamaMathlib.Families.UnaryFrames

/-! Exact singleton kernel closures for L_n and M_n.
All replacements are derived from Tree.locate_slot, not assumed. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

theorem singleton_closure_in_frame (L : Set (Word Letter))
    (x : Word Letter) (c : Context Letter)
    (h : c.1 ++ x ++ c.2 ∈ L) :
    closure L {x} ⊆ exemplars L {c} := by
  intro w hw d hd
  have he : d = c := hd
  subst d
  apply hw c
  intro y hy
  have hy' : y = x := hy
  simpa only [hy'] using h

theorem unaryWord_has_mark (i : Nat) (hi : 0 < i) :
    unaryOpen ∈ unaryWord i := by
  cases i with
  | zero => omega
  | succ i => simp [unaryWord_succ]

theorem fullLanguage_singleton_kernel (i k : Nat) :
    closure (fullLanguage (i+k)) {unaryWord i} = fullLanguage i := by
  apply Set.Subset.antisymm
  · have he := fullLanguage_singleton_frame i k
    have hw : unaryWord i ∈ exemplars (fullLanguage (i+k)) {unaryFrame k} := by
      rw [he]
      exact unaryWord_mem i
    rw [← he]
    exact singleton_closure_in_frame _ _ _ (hw (unaryFrame k) (by simp))
  · intro w hw c hc
    exact fullLanguage_replace (i+k) i c.1 c.2 (unaryWord i) w
      (unaryWord_mem i) hw (hc _ (by simp))

theorem clean_singleton_deleted_closure (i k : Nat) :
    closure (deletedLanguage (i+(k+1))) {cleanWord i} = fullLanguage i := by
  apply Set.Subset.antisymm
  · have he := deletedLanguage_inner_frame i k
    have hw : cleanWord i ∈ exemplars (deletedLanguage (i+(k+1))) {unaryFrame (k+1)} := by
      rw [he]
      exact cleanWord_mem i
    rw [← he]
    exact singleton_closure_in_frame _ _ _ (hw (unaryFrame (k+1)) (by simp))
  · intro w hw c hc
    have h := hc (cleanWord i) (by simp)
    have hfull := fullLanguage_replace (i+(k+1)) i c.1 c.2 (cleanWord i) w
      (cleanWord_mem i) hw h.1
    have hmark := (deleted_iff_marked h.1).mp h
    have houtside : unaryOpen ∈ c.1 ∨ unaryOpen ∈ c.2 := by
      simpa [List.mem_append, cleanWord_no_mark i] using hmark
    apply (deleted_iff_marked hfull).mpr
    rcases houtside with hl | hr
    · simp [List.mem_append,hl]
    · simp [List.mem_append,hr]

def cleanFrame (i : Nat) : Nat → Context Letter
  | 0 => ([],[])
  | k+1 => (binaryOpen :: (cleanFrame i k).1,
      (cleanFrame i k).2 ++ cleanWord (i+k) ++ [binaryClose])

theorem cleanFrame_slot (i k : Nat) :
    TreeSlot (i+k) i (cleanFrame i k).1 (cleanFrame i k).2 := by
  induction k with
  | zero => exact TreeSlot.root i
  | succ k ih => exact TreeSlot.left (cleanTree (i+k)) ih

theorem cleanFrame_plug (i k : Nat) :
    (cleanFrame i k).1 ++ cleanWord i ++ (cleanFrame i k).2 = cleanWord (i+k) := by
  induction k with
  | zero => simp [cleanFrame]
  | succ k ih =>
    rw [show i+(k+1) = (i+k)+1 by omega, cleanWord_succ]
    have h := congrArg (fun w : Word Letter =>
      [binaryOpen] ++ w ++ cleanWord (i+k) ++ [binaryClose]) ih
    simpa [cleanFrame, List.append_assoc] using h

theorem marked_singleton_deleted_closure (i k : Nat) (hi : 0 < i) :
    closure (deletedLanguage (i+k)) {unaryWord i} = deletedLanguage i := by
  have huf : unaryWord i ∈ deletedLanguage i :=
    (deleted_iff_marked (unaryWord_mem i)).mpr (unaryWord_has_mark i hi)
  apply Set.Subset.antisymm
  · intro w hw
    have hfull : w ∈ fullLanguage i := by
      cases k with
      | zero =>
        have hh := closure_singleton_subset_language (deletedLanguage i) (unaryWord i) huf hw
        exact hh.1
      | succ k =>
        have he := deletedLanguage_inner_frame i k
        have hu : unaryWord i ∈ exemplars (deletedLanguage (i+(k+1))) {unaryFrame (k+1)} := by
          rw [he]
          exact unaryWord_mem i
        rw [← he]
        exact singleton_closure_in_frame _ _ _ (hu (unaryFrame (k+1)) (by simp)) hw
    refine ⟨hfull, ?_⟩
    intro he
    have hw' : w = cleanWord i := he
    let c := cleanFrame i k
    have hcontext : c ∈ frames (deletedLanguage (i+k)) {unaryWord i} := by
      intro z hz
      have hz' : z = unaryWord i := hz
      subst z
      obtain ⟨t,ht⟩ := (cleanFrame_slot i k).plug (unaryTree i)
      have ht' : c.1 ++ unaryWord i ++ c.2 ∈ fullLanguage (i+k) := ⟨t,ht⟩
      apply (deleted_iff_marked ht').mpr
      have hm := unaryWord_has_mark i hi
      simp [List.mem_append,hm]
    have hbad := hw c hcontext
    rw [hw'] at hbad
    change (cleanFrame i k).1 ++ cleanWord i ++ (cleanFrame i k).2 ∈ deletedLanguage (i+k) at hbad
    rw [cleanFrame_plug] at hbad
    exact hbad.2 rfl
  · intro w hw c hc
    have h := hc (unaryWord i) (by simp)
    have hfull := fullLanguage_replace (i+k) i c.1 c.2 (unaryWord i) w
      (unaryWord_mem i) hw.1 h.1
    have hmark := (deleted_iff_marked hw.1).mp hw
    apply (deleted_iff_marked hfull).mpr
    simp [List.mem_append,hmark]

end KuriyamaMathlib.BracketedDoubling
