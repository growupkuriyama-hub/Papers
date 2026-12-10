import KuriyamaMathlib.CFG.FiniteLanguagePumping

/-! Counting layer of the kernel lower bound (Paper 09 thm:general-lower).
This proves the bound FROM an actual prefix cover. Constructing such a
cover from a minimal derivation, including the empty-suffix case, remains
a separate theorem; this file does not claim the full lower bound. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem flatten_length_le (pieces : List (Word α)) (b : Nat)
    (h : ∀ w ∈ pieces, w.length ≤ b) :
    pieces.flatten.length ≤ pieces.length * b := by
  induction pieces with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have hws : ∀ x ∈ ws, x.length ≤ b := by
      intro x hx
      exact h x (by simp [hx])
    have ht := ih hws
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- A piece of the prefix is either a terminal-sized contribution or a
nonterminal yield at a specific occurrence inside the prefix. -/
def CapturablePiece (R : MixedRules N α) (I : Set N)
    (Rword T x : Word α) : Prop :=
  x.length ≤ 1 ∨ ∃ (A : N) (p q₀ : Word α),
    p ++ x ++ q₀ = Rword ∧ ReachingContext R I A p (q₀ ++ T) ∧
      x ∈ LeastClosedLanguage R A

theorem capturablePiece_length_le (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ x : Word α)
    (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (h : CapturablePiece R I Rword T x) :
    x.length ≤ max κ 1 := by
  rcases h with h | ⟨A, p, q₀, hs, hr, hx⟩
  · exact h.trans (Nat.le_max_right κ 1)
  · exact (hκ A x (grammar_kernel_capture R I K hK Rword T T₀ p x q₀ A hc hs hr hx)).trans
      (Nat.le_max_left κ 1)

theorem kernel_lower_bound_of_cover (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ ρ n : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (pieces : List (Word α)) (hflat : pieces.flatten = Rword)
    (hcount : pieces.length ≤ ρ * n)
    (hpieces : ∀ x ∈ pieces, CapturablePiece R I Rword T x) :
    Rword.length ≤ ρ * n * max κ 1 := by
  have hlen := flatten_length_le pieces (max κ 1)
    (fun x hx => capturablePiece_length_le R I K hK Rword T T₀ x hc κ hκ (hpieces x hx))
  rw [hflat] at hlen
  exact hlen.trans (Nat.mul_le_mul_right (max κ 1) hcount)

end KuriyamaMathlib
