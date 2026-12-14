import P13.DiagnosticSupport.TransitionBoundedBranch
import Mathlib.Tactic.Ring

/-! A streaming nondeterministic verifier for failure of the condition.
No guessed path is stored: one guessed letter updates the current
vertex and decrements a bounded counter. The final NL-completeness
statement also needs the output reduction and complement closure. -/
namespace P11.FixedTyping.LabelledGraph.Stream

variable {A V Q : Type*}

/-- Success of a single bounded walk. The machine needs only the
current vertex, its target, and its remaining bound. -/
inductive Walk (d : V → A → V) (goal : V) : ℕ → V → Prop
  | stop (fuel) : Walk d goal fuel goal
  | move {fuel cur} (a : A) :
      Walk d goal fuel (d cur a) → Walk d goal (fuel+1) cur

theorem walk_spec (d : V → A → V) (goal p : V) (k : ℕ) :
    Walk d goal k p ↔ ∃ w, read d p w = goal ∧ w.length ≤ k := by
  constructor
  · intro h
    induction h with
    | stop k => exact ⟨[],rfl,Nat.zero_le k⟩
    | move a _ ih =>
      obtain ⟨w,hw,hl⟩ := ih
      exact ⟨a::w,hw,Nat.succ_le_succ hl⟩
  · rintro ⟨w,he,hk⟩
    induction w generalizing p k with
    | nil =>
      change p = goal at he
      subst p
      exact .stop _
    | cons a w ih =>
      cases k with
      | zero => simp at hk
      | succ k => exact .move a (ih _ _ he (Nat.le_of_succ_le_succ hk))

/-- Guess and retain the initial pair, target diagonal, and two
different first labels, then invoke the same streaming walk three times.
Only one of the walks is in progress at any time. -/
def VerifiesFailure (d : Q → A → Q) (k : ℕ) : Prop :=
  ∃ p : Q × Q, p.1 ≠ p.2 ∧ ∃ z : Q, ∃ a b : A, a ≠ b ∧
    Walk (pairStep d) p k (pairStep d p a) ∧
    Walk (pairStep d) p k (pairStep d p b) ∧ Walk (pairStep d) (z,z) k p

theorem verifies_iff_short (d : Q → A → Q) (B : ℕ) (hB : 0 < B) :
    VerifiesFailure d (B-1) ↔ ShortBranch d B := by
  constructor
  · rintro ⟨p,hp,z,a,b,hab,h₁,h₂,h₃⟩
    obtain ⟨x,hx,hxL⟩ := (walk_spec _ _ _ _).mp h₁
    obtain ⟨y,hy,hyL⟩ := (walk_spec _ _ _ _).mp h₂
    obtain ⟨w,hw,hwL⟩ := (walk_spec _ _ _ _).mp h₃
    exact ⟨p,hp,z,a,b,hab,x,y,w,hx,hy,hw,by omega,by omega,by omega⟩
  · rintro ⟨p,hp,z,a,b,hab,x,y,w,hx,hy,hw,hxL,hyL,hwL⟩
    exact ⟨p,hp,z,a,b,hab,(walk_spec _ _ _ _).mpr ⟨x,hx,by omega⟩,
      (walk_spec _ _ _ _).mpr ⟨y,hy,by omega⟩,(walk_spec _ _ _ _).mpr ⟨w,hw,by omega⟩⟩

theorem verifies_failure {n m : ℕ} (d : Fin n → Fin m → Fin n)
    (K : MinimalIdeal (Generated d)) (hn : 0 < n) :
    VerifiesFailure d (n^2-1) ↔ ¬ FibreCondition K (Generated.typing d) := by
  simpa only [Fintype.card_fin] using
    (verifies_iff_short d (Fintype.card (Fin n)^2) (Nat.pow_pos (by simpa using hn))).trans
      (Generated.failure_iff_short d K).symm

/-- Indexed scratch memory: initial pair, diagonal state, the two
initial labels, current pair, countdown, and one of four control phases.
The input table is read-only. No witness spelling is retained. -/
abbrev Registers (n m : ℕ) :=
  (Fin n × Fin n) × Fin n × Fin m × Fin m × (Fin n × Fin n) × Fin (n^2) × Fin 4

theorem registers_card (n m : ℕ) : Fintype.card (Registers n m) = 4*n^7*m^2 := by
  simp only [Registers,Fintype.card_prod,Fintype.card_fin]
  ring

theorem registers_polynomial (n m : ℕ) :
    Fintype.card (Registers n m) ≤ 4*(n+m+2)^9 := by
  rw [registers_card]
  calc
    _ ≤ 4*(n+m+2)^7*(n+m+2)^2 := by gcongr <;> omega
    _ = _ := by ring

/-- Each input-edge lookup uses indices under the product of its
dimensions, so adding an input address does not change the logarithmic
register regime. -/
theorem table_address_lt {n m : ℕ} (state : Fin n) (letter : Fin m) :
    state.val*m+letter.val < n*m := by
  have hs := Nat.mul_le_mul_right m (Nat.succ_le_of_lt state.isLt)
  rw [Nat.succ_mul] at hs
  omega

end P11.FixedTyping.LabelledGraph.Stream
