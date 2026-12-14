import P13.AppendixRadixLanguage

/-! Short marked derivation constructors for the radix grammar.
Each later radix level introduces only K-1 one-letter siblings. -/
namespace P13.AppendixRadix
open P11.FixedTyping P13.OriginalThickness

theorem base_shortcut {D n : ℕ} (i : Letter D) :
    (grammar D n).Parse [.inr (.inl i.castSucc)] [i] :=
  parse_singleton (legal (.inl i)) (.letter .nil)

theorem short_stage {D n : ℕ} (i : Letter D) (j : ℕ) (hj : j≤n) :
    (grammar D n).Parse [.inr (.inr (i,⟨j,Nat.lt_succ_of_le hj⟩))]
      (List.replicate (2^j) i) := by
  induction j with
  | zero => exact parse_singleton (legal (.inr (.inl i))) (base_shortcut i)
  | succ j ih =>
    let b : Fin n := ⟨j,hj⟩
    have p := ih (Nat.le_of_succ_le hj)
    have hp := parse_singleton (legal (.inr (.inr (.inl (i,b))))) (p.append p)
    simpa only [←List.replicate_add,pow_succ,Nat.mul_two] using hp

theorem extend_stage {D n : ℕ} (r : (grammar D n).RuleName) (i : Letter D)
    {j l : ℕ} (hj : j ≤ l) (hl : l≤n) {u : List (Letter D)}
    (h : Uses (grammar D n) r [.inr (.inr (i,⟨j,Nat.lt_succ_of_le (hj.trans hl)⟩))] u) :
    ∃ w,Uses (grammar D n) r [.inr (.inr (i,⟨l,Nat.lt_succ_of_le hl⟩))] w ∧
      w.length+2^j=u.length+2^l := by
  induction l,hj using Nat.le_induction with
  | base => exact ⟨u,h,rfl⟩
  | succ l hJL ih =>
    have hL := Nat.le_of_succ_le hl
    let j' : Fin n := ⟨l,hl⟩
    obtain ⟨w,hW,hEq⟩ := ih hL h
    refine ⟨w++List.replicate (2^l) i,
      Uses.singleton_body (legal (.inr (.inr (.inl (i,j')))))
        (hW.append_parse (short_stage i l hL)),?_⟩
    rw [List.length_append,List.length_replicate,pow_succ,Nat.mul_two]
    omega

theorem stage_to_base {D n : ℕ} (r : (grammar D n).RuleName) (i : Letter D) (j : Fin (n+1))
    {u : List (Letter D)} (h : Uses (grammar D n) r [.inr (.inr (i,j))] u) :
    ∃ w,Uses (grammar D n) r [.inr (.inl i.succ)] w ∧
      w.length+2^j.val=u.length+radix n := by
  obtain ⟨w,hW,hEq⟩ := extend_stage r i (Nat.le_of_lt_succ j.isLt) le_rfl h
  refine ⟨w++List.replicate (2^n) i,
    Uses.singleton_body (legal (.inr (.inr (.inr i))))
      (hW.append_parse (short_stage i n le_rfl)),?_⟩
  rw [List.length_append,List.length_replicate,radix,pow_succ,Nat.mul_two]
  omega

theorem extend_base_once {D n : ℕ} (r : (grammar D n).RuleName) (i : Letter D)
    {u : List (Letter D)} (hu : Uses (grammar D n) r [.inr (.inl i.castSucc)] u) :
    ∃ w,Uses (grammar D n) r [.inr (.inl i.succ)] w ∧
      w.length=u.length+(radix n-1) := by
  obtain ⟨w,hW,hEq⟩ := stage_to_base r i 0 (Uses.singleton_body (legal (.inr (.inl i))) hu)
  have hP : 0<radix n := (by decide : 0<1).trans (positive_radix n)
  change w.length+1=u.length+radix n at hEq
  exact ⟨w,hW,by omega⟩

theorem extend_base {D n : ℕ} (r : (grammar D n).RuleName) {i j : ℕ}
    (hi : i ≤ j) (hj : j≤D+1) {u : List (Letter D)}
    (h : Uses (grammar D n) r [.inr (.inl ⟨i,Nat.lt_succ_of_le (hi.trans hj)⟩)] u) :
    ∃ w,Uses (grammar D n) r [.inr (.inl ⟨j,Nat.lt_succ_of_le hj⟩)] w ∧
      w.length=u.length+(j-i)*(radix n-1) := by
  induction j,hi using Nat.le_induction with
  | base => exact ⟨u,h,by simp⟩
  | succ j hJ ih =>
    obtain ⟨w,hW,hEq⟩ := ih (Nat.le_of_succ_le hj) h
    let t : Letter D := ⟨j,hj⟩
    obtain ⟨z,hZ,hLen⟩ := extend_base_once r t hW
    refine ⟨z,hZ,?_⟩
    rw [hLen,hEq,show j+1-i=j-i+1 by omega,Nat.add_mul,Nat.one_mul,Nat.add_assoc]

end P13.AppendixRadix
