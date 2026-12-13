import P13.NativeLearnerCoverage

/-! A local checked native rule identifies two objects of the same
typed distribution in every promised language containing the data.
The theorem does not require the comparison language to be presented. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.TupleContext P13.SortedLearning
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}
variable (B : Finset (Word A)) (s : PosWord A →ₙ* S) (c : Word A→Word A) (K : Finset (Word A))

omit [DecidableEq A] [DecidableEq S] in
theorem typed_equiv_iff_signature {d : Fin f} (hf : 0<f) {L : Set (Word A)}
    {a b : Objects A f d} :
    (signature hf s).Equiv (liftLang L) a b ↔ typedEquiv s L a b := by
  constructor
  · rintro ⟨ht,hD⟩
    exact ⟨ht,Set.ext fun E => hD E⟩
  · intro h
    exact ⟨h.1,fun E => accept_of_equiv h E⟩

theorem tested_names_equiv {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) (x : Objects A f dst) (ys : ∀ j, Objects A f (src j))
    {L : Set (Word A)} {h : ℕ} (hf : f≤h) (hL : SubUpTo s L h)
    (hK : (K : Set (Word A))⊆L) (hC : ∀ w, c w∈L ↔ w∈L)
    (passed : (x,ys)∈namesTable B s c K p) :
    typedEquiv s L x (p.val.eval ys) := by
  obtain ⟨_,_,ht,E,_,_,_,h₁,h₂⟩ := (names_exact B s c K p x ys).mp passed
  exact hL _ (Nat.succ_pos _) ((show dst.val+1≤f from dst.isLt).trans hf) ht ⟨E,(hC _).mp (hK h₁),(hC _).mp (hK h₂)⟩

omit [DecidableEq A] [DecidableEq S] in
theorem same_language_under_used_names {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) {xs ys : ∀ j, Objects A f (src j)}
    {L : Set (Word A)} (h : ∀ j, typedEquiv s L (xs j) (ys j)) :
    typedEquiv s L (p.val.eval xs) (p.val.eval ys) := by
  have hf : 0<f := (Nat.zero_lt_succ _).trans_le dst.isLt
  apply (typed_equiv_iff_signature s hf).mp
  exact (signature hf s).equiv_apply p (fun j => (typed_equiv_iff_signature s hf).mpr (h j))

end P13.MCFG.TupleLearning.NativeLearner
