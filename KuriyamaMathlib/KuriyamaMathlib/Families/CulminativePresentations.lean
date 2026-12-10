import KuriyamaMathlib.Families.CulminativeCFG
import KuriyamaMathlib.Families.SingletonKernels
import KuriyamaMathlib.Learning.DualRootContexts
import KuriyamaMathlib.Paper09.MarkedNodeBound

/-! Exact singleton frames and singleton kernels for the exactly-one-mark
language. Only the specific left-spine slots needed for J_n are used. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

theorem cleanWord_count_zero (i : Nat) : (cleanWord i).count unaryOpen=0 := by
  change (cleanTree i).serialize.count unaryOpen=0
  rw [Tree.markCount_serialize,cleanTree_markCount]

theorem cleanFrame_full_iff (i d : Nat) (w : Word Letter) :
    (cleanFrame i d).1++w++(cleanFrame i d).2∈fullLanguage (i+d) ↔ w∈fullLanguage i := by
  induction d with
  | zero => simp [cleanFrame]
  | succ d ih =>
    have he : (cleanFrame i (d+1)).1++w++(cleanFrame i (d+1)).2 =
        binaryWord ((cleanFrame i d).1++w++(cleanFrame i d).2) (cleanWord (i+d)) := by
      simp [cleanFrame,binaryWord,List.append_assoc]
    rw [he,show i+(d+1)=i+d+1 by omega,binary_left_root_iff (cleanWord_mem (i+d)),ih]

theorem cleanFrame_count_zero (i d : Nat) :
    (cleanFrame i d).1.count unaryOpen+(cleanFrame i d).2.count unaryOpen=0 := by
  have h := congrArg (fun w : Word Letter => w.count unaryOpen) (cleanFrame_plug i d)
  simp only [List.count_append,cleanWord_count_zero,Nat.add_zero] at h
  exact h

theorem cleanFrame_oneMark_iff (i d : Nat) (w : Word Letter) :
    (cleanFrame i d).1++w++(cleanFrame i d).2∈oneMarkLanguage (i+d) ↔
      w∈oneMarkLanguage i := by
  rw [oneMarkLanguage_iff,oneMarkLanguage_iff,cleanFrame_full_iff]
  have h := cleanFrame_count_zero i d
  simp only [List.count_append]
  constructor
  · rintro ⟨hw,hc⟩
    exact ⟨hw,by omega⟩
  · rintro ⟨hw,hc⟩
    exact ⟨hw,by omega⟩

def outerMarkedFrame (i d : Nat) : Context Letter :=
  (unaryOpen :: (cleanFrame i d).1,(cleanFrame i d).2++[unaryClose])

theorem outerMarkedFrame_oneMark_iff (i d : Nat) (w : Word Letter) :
    (outerMarkedFrame i d).1++w++(outerMarkedFrame i d).2∈oneMarkLanguage (i+d+1) ↔
      w=cleanWord i := by
  have he : (outerMarkedFrame i d).1++w++(outerMarkedFrame i d).2=
      [unaryOpen]++((cleanFrame i d).1++w++(cleanFrame i d).2)++[unaryClose] := by
    simp [outerMarkedFrame,List.append_assoc]
  rw [he,oneMarkLanguage_iff,unary_root_iff,cleanFrame_full_iff]
  have hz := cleanFrame_count_zero i d
  have hc : ([unaryOpen]++((cleanFrame i d).1++w++(cleanFrame i d).2)++[unaryClose]).count unaryOpen =
      1+w.count unaryOpen := by
    simp [List.count_append] <;> omega
  rw [hc]
  constructor
  · rintro ⟨⟨t,rfl⟩,h⟩
    apply t.zero_mark_serialize
    rw [← t.markCount_serialize]
    omega
  · rintro rfl
    exact ⟨cleanWord_mem i,by simp [cleanWord_count_zero]⟩

theorem oneMark_cleanFrame_quotient (i d : Nat) :
    exemplars (oneMarkLanguage (i+d)) {cleanFrame i d}=oneMarkLanguage i := by
  ext w
  constructor
  · intro hw
    exact (cleanFrame_oneMark_iff i d w).mp (hw _ (by simp))
  · intro hw c hc
    have he : c=cleanFrame i d := hc
    subst c
    exact (cleanFrame_oneMark_iff i d w).mpr hw

theorem oneMark_outerFrame_quotient (i d : Nat) :
    exemplars (oneMarkLanguage (i+d+1)) {outerMarkedFrame i d}={cleanWord i} := by
  ext w
  constructor
  · intro hw
    exact (outerMarkedFrame_oneMark_iff i d w).mp (hw _ (by simp))
  · intro hw c hc
    have he : c=outerMarkedFrame i d := hc
    subst c
    exact (outerMarkedFrame_oneMark_iff i d w).mpr hw

theorem singleMarkWord_oneMark (i : Nat) : singleMarkWord i∈oneMarkLanguage (i+1) :=
  ⟨Tree.unary (cleanTree i),rfl,by simp [Tree.markCount,cleanTree_markCount]⟩

theorem oneMark_singleton_kernel (i d : Nat) :
    closure (oneMarkLanguage (i+1+d)) {singleMarkWord i}=oneMarkLanguage (i+1) := by
  apply Set.Subset.antisymm
  · rw [← oneMark_cleanFrame_quotient (i+1) d]
    apply singleton_closure_in_frame
    exact (cleanFrame_oneMark_iff (i+1) d _).mpr (singleMarkWord_oneMark i)
  · intro w hw c hc
    have h := hc (singleMarkWord i) (by simp)
    have hf := (oneMarkLanguage_iff _ _).mp h
    have hw' := (oneMarkLanguage_iff _ _).mp hw
    have hs := (oneMarkLanguage_iff _ _).mp (singleMarkWord_oneMark i)
    apply (oneMarkLanguage_iff _ _).mpr
    refine ⟨fullLanguage_replace (i+1+d) (i+1) c.1 c.2 (singleMarkWord i) w
      hs.1 hw'.1 hf.1,?_⟩
    simp only [List.count_append,hs.2] at hf
    simp only [List.count_append,hw'.2]
    exact hf.2

theorem oneMark_clean_kernel (i d : Nat) :
    closure (oneMarkLanguage (i+d+1)) {cleanWord i}={cleanWord i} := by
  apply Set.Subset.antisymm
  · calc
      closure (oneMarkLanguage (i+d+1)) {cleanWord i} ⊆
          exemplars (oneMarkLanguage (i+d+1)) {outerMarkedFrame i d} :=
        singleton_closure_in_frame _ _ _ ((outerMarkedFrame_oneMark_iff i d _).mpr rfl)
      _ = {cleanWord i} := oneMark_outerFrame_quotient i d
  · exact subset_closure _ _

def oneMarkFrame {n : Nat} (A : MarkNT n) : Context Letter :=
  if A.2 then cleanFrame (markLevel A) (n-markLevel A)
  else outerMarkedFrame (markLevel A) (n-markLevel A-1)

def oneMarkKernelWord {n : Nat} (A : MarkNT n) : Word Letter :=
  if A.2 then singleMarkWord (markLevel A-1) else cleanWord (markLevel A)

theorem oneMarkRules_strong_frame (k : Nat) (A : MarkNT (k+1)) :
    LeastClosedLanguage (oneMarkRules (k+1)) A =
      exemplars (oneMarkLanguage (k+1)) {oneMarkFrame A} := by
  cases hb : A.2 with
  | false =>
    have hi := markLevel_unmarked_lt A hb
    have h := oneMark_outerFrame_quotient (markLevel A) (k+1-markLevel A-1)
    rw [show markLevel A+(k+1-markLevel A-1)+1=k+1 by omega] at h
    rw [oneMarkRules_clean_yield A hb]
    simpa [oneMarkFrame,hb] using h.symm
  | true =>
    have hi := markLevel_le A
    have h := oneMark_cleanFrame_quotient (markLevel A) (k+1-markLevel A)
    rw [show markLevel A+(k+1-markLevel A)=k+1 by omega] at h
    rw [oneMarkRules_marked_yield A hb]
    simpa [oneMarkFrame,hb] using h.symm

theorem oneMarkRules_strong_kernel (k : Nat) (A : MarkNT (k+1)) :
    LeastClosedLanguage (oneMarkRules (k+1)) A =
      closure (oneMarkLanguage (k+1)) {oneMarkKernelWord A} := by
  cases hb : A.2 with
  | false =>
    have hi := markLevel_unmarked_lt A hb
    have h := oneMark_clean_kernel (markLevel A) (k+1-markLevel A-1)
    rw [show markLevel A+(k+1-markLevel A-1)+1=k+1 by omega] at h
    rw [oneMarkRules_clean_yield A hb]
    simpa [oneMarkKernelWord,hb] using h.symm
  | true =>
    have hi := markLevel_le A
    have hp := markLevel_marked_pos A hb
    have h := oneMark_singleton_kernel (markLevel A-1) (k+1-markLevel A)
    rw [show markLevel A-1+1=markLevel A by omega,
      show markLevel A+(k+1-markLevel A)=k+1 by omega] at h
    rw [oneMarkRules_marked_yield A hb]
    simpa [oneMarkKernelWord,hb] using h.symm

theorem oneMarkKernelWord_length (k : Nat) (A : MarkNT (k+1)) :
    (oneMarkKernelWord A).length≤3*2^k := by
  cases hb : A.2 with
  | false =>
    have hi := markLevel_unmarked_lt A hb
    have hp : 2^markLevel A≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [oneMarkKernelWord,hb,Bool.false_eq_true,if_false,cleanWord_length]
    omega
  | true =>
    have hi := markLevel_le A
    have hp : 2^(markLevel A-1)≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [oneMarkKernelWord,hb,if_true,singleMarkWord_length]
    omega

theorem oneMarkKernelWord_max_attained (k : Nat) :
    (oneMarkKernelWord (markedStart k)).length=3*2^k := by
  change (singleMarkWord ((k+1)-1)).length=3*2^k
  rw [show k+1-1=k by omega,singleMarkWord_length]

theorem oneMarkFrame_length (k : Nat) (hk : 1≤k) (A : MarkNT (k+1)) :
    (oneMarkFrame A).1.length+(oneMarkFrame A).2.length≤3*2^(k+1)-6 := by
  cases hb : A.2 with
  | false =>
    have hi := markLevel_unmarked_lt A hb
    have h := congrArg List.length (cleanFrame_plug (markLevel A) (k+1-markLevel A-1))
    rw [show markLevel A+(k+1-markLevel A-1)=k by omega] at h
    have h1 := cleanWord_length_add_two k
    have hp : 2≤2^k := by
      calc
        2 = 2^1 := by decide
        _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    simp only [List.length_append] at h
    simp [oneMarkFrame,hb,outerMarkedFrame,List.length_append,pow_succ]
    omega
  | true =>
    have hi := markLevel_le A
    have hpos := markLevel_marked_pos A hb
    have h := congrArg List.length (cleanFrame_plug (markLevel A) (k+1-markLevel A))
    rw [show markLevel A+(k+1-markLevel A)=k+1 by omega] at h
    have h1 := cleanWord_length_add_two (k+1)
    have h2 := cleanWord_length_add_two (markLevel A)
    have hp : 2≤2^markLevel A := by
      calc
        2 = 2^1 := by decide
        _ ≤ 2^markLevel A := Nat.pow_le_pow_right (by decide) hpos
    simp only [List.length_append] at h
    simp only [oneMarkFrame,hb,if_true]
    omega

end KuriyamaMathlib.BracketedDoubling
