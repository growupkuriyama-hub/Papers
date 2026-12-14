import P13.AppendixLinearGrammarComplete
import P13.GeneralRuleReach

/-! Reachability, productivity and both exact thickness measures
for the Appendix A.2 presentation. -/
namespace P13.AppendixLinear
open P11.FixedTyping P13.OriginalThickness
variable {A : Type*} [DecidableEq A] (a d : A) (q k : ℕ)

theorem a_access (i j : ℕ) (hi : i≤j) (hj : j≤q) :
    Access (linearGrammar a d q k) (aLabel ⟨j,Nat.lt_succ_of_le hj⟩)
      (aLabel ⟨i,Nat.lt_succ_of_le (hi.trans hj)⟩) := by
  induction j,hi using Nat.le_induction with
  | base => exact .refl _
  | succ j h ij =>
    let l : Fin q := ⟨j,hj⟩
    have he := legal_row a d (q:=q) (k:=k) (.inr (.inl l))
    have hE : Edge (linearGrammar a d q k) (aLabel l.succ) (aLabel l.castSucc) := by
      exact ⟨_,he,by simp⟩
    exact .step hE (ij (Nat.le_of_succ_le hj))

theorem c_access (i j : ℕ) (hi : i≤j) (hj : j≤k) :
    Access (linearGrammar a d q k) (cLabel ⟨j,Nat.lt_succ_of_le hj⟩)
      (cLabel ⟨i,Nat.lt_succ_of_le (hi.trans hj)⟩) := by
  induction j,hi using Nat.le_induction with
  | base => exact .refl _
  | succ j h ij =>
    let l : Fin k := ⟨j,hj⟩
    have he := legal_row a d (q:=q) (k:=k) (.inr (.inr (.inr (.inr (.inr l)))))
    have hE : Edge (linearGrammar a d q k) (cLabel l.succ) (cLabel l.castSucc) := by
      exact ⟨_,he,by simp⟩
    exact .step hE (ij (Nat.le_of_succ_le hj))

theorem h_entry (j : Fin (q+1)) :
    Edge (linearGrammar a d q k) (aLabel j) (hLabel j) :=
  ⟨_,legal_row a d (.inl j),by simp⟩

theorem c_entry : Edge (linearGrammar a d q k) (hLabel 0) (cLabel (top k)) :=
  ⟨_,legal_row a d (.inr (.inr (.inl ()))),by simp⟩

theorem linear_all_reachable (X : NT q k) :
    Access (linearGrammar a d q k) (aLabel (top q)) X := by
  rcases X with (X|(X|X))
  · exact a_access a d q k X.val q (Nat.le_of_lt_succ X.isLt) le_rfl
  · exact (a_access a d q k X.val q (Nat.le_of_lt_succ X.isLt) le_rfl).trans
      (.step (h_entry a d q k X) (.refl _))
  · exact (a_access a d q k 0 q (Nat.zero_le _) le_rfl).trans
      (.step (h_entry a d q k 0) (.step (c_entry a d q k)
        (c_access a d q k X.val k (Nat.le_of_lt_succ X.isLt) le_rfl)))

theorem linear_marked (r : (linearGrammar a d q k).RuleName) :
    ∃ w,Uses (linearGrammar a d q k) r [.inr (aLabel (top q))] w :=
  productive_access_marks (linear_all_productive a d q k) (linear_all_reachable a d q k) r

theorem successful_length {w : List A} (h : (linearGrammar a d q k).Parse [.inr (aLabel (top q))] w) :
    w.length=width (2^k) q := by
  have hW : FreeMonoid.ofList w∈(linearGrammar a d q k).lang :=
    ⟨_,Finset.mem_singleton_self _,w,h,rfl⟩
  rw [linear_grammar_exact] at hW
  obtain ⟨i,hi,he⟩ := hW
  have hh := congrArg FreeMonoid.length he
  change w.length=(targetWord a d (2^k) q i).length at hh
  rw [hh,word_length _ _ _ _ _ hi]

theorem least_thickness (T : ℕ) : RuleThickness (linearGrammar a d q k) T ↔ width (2^k) q≤T := by
  constructor
  · intro h
    -- Use the actual base rule of A_0, not a synthetic initial production.
    let r : (linearGrammar a d q k).RuleName := ⟨row a d (.inl 0),legal_row a d (.inl 0)⟩
    obtain ⟨X,hI,w,hu,hL⟩ := h.2 r
    have hx : X=aLabel (top q) := Finset.mem_singleton.mp hI
    subst X
    exact (successful_length a d q k hu.to_parse).symm.trans_le hL
  · intro h
    refine ⟨(show 0<width (2^k) q from Nat.succ_pos _).trans_le h,fun r => ?_⟩
    obtain ⟨w,hw⟩ := linear_marked a d q k r
    exact ⟨_,Finset.mem_singleton_self _,w,hw,(successful_length a d q k hw.to_parse).trans_le h⟩

theorem least_plain_thickness (T : ℕ) :
    (linearGrammar a d q k).HasShort T ↔ width (2^k) q≤T := by
  constructor
  · intro h
    obtain ⟨w,hw,hT⟩ := h (produceA a d q k q le_rfl 0 (Nat.zero_le _))
    exact (successful_length a d q k hw).symm.trans_le hT
  · intro h X _ _
    rcases X with (X|(X|X))
    · have hi : X.val≤q := Nat.le_of_lt_succ X.isLt
      refine ⟨_,produceA a d q k X.val hi 0 (Nat.zero_le _),?_⟩
      rw [word_length _ _ _ _ _ (Nat.zero_le _)]
      exact (show width (2^k) X.val≤width (2^k) q by unfold width; omega).trans h
    · have hi : X.val≤q := Nat.le_of_lt_succ X.isLt
      refine ⟨_,produceH a d q k X.val hi,?_⟩
      rw [List.length_replicate]
      exact (show 2^k+2*X.val≤width (2^k) q by unfold width; omega).trans h
    · have hi : X.val≤k := Nat.le_of_lt_succ X.isLt
      refine ⟨_,produceC a d q k X.val hi,?_⟩
      rw [List.length_replicate]
      exact (Nat.pow_le_pow_right (by decide : 0<2) hi).trans
        ((show 2^k≤width (2^k) q by unfold width; omega).trans h)

end P13.AppendixLinear
