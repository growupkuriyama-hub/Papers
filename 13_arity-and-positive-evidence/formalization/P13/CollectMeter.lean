import P13.CollectSharpRegular

/-! Lift a proved per-step cost bound to the actual collecting scan.
This does not establish a particular operation-cost model on its own. -/
namespace P13.Collect

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

def meteredCore
    (next : List (Entry A) → Word A → Option (List (Entry A) × Word A))
    (debit : List (Entry A) → Word A → ℕ) :
    ℕ → List (Entry A) → Word A → (List (Entry A) × Word A) × ℕ
  | 0, es, w => ((es,w),0)
  | n+1, es, w =>
    let d := debit es w
    match next es w with
    | none => ((es,w),d)
    | some (es',w') =>
      let z := meteredCore next debit n es' w'
      (z.1,d+z.2)

theorem meteredCore_fst
    (next : List (Entry A) → Word A → Option (List (Entry A) × Word A))
    (debit : List (Entry A) → Word A → ℕ) (n : ℕ) (es : List (Entry A)) (w : Word A) :
    (meteredCore next debit n es w).1 = scanCore next n es w := by
  induction n generalizing es w with
  | zero => rfl
  | succ n ih =>
    simp only [meteredCore,scanCore]
    cases hn : next es w with
    | none => rfl
    | some z =>
      obtain ⟨es',w'⟩ := z
      exact ih es' w'

theorem meteredCore_le
    (next : List (Entry A) → Word A → Option (List (Entry A) × Word A))
    (debit : List (Entry A) → Word A → ℕ)
    {Good : List (Entry A) → Word A → Prop}
    (stable : ∀ {es w es' w'}, Good es w → next es w=some (es',w') → Good es' w')
    {C : ℕ} (bound : ∀ {es w}, Good es w → debit es w≤C)
    (n : ℕ) (es : List (Entry A)) (w : Word A) (h : Good es w) :
    (meteredCore next debit n es w).2 ≤ n*C := by
  induction n generalizing es w with
  | zero => simp [meteredCore]
  | succ n ih =>
    simp only [meteredCore]
    cases hn : next es w with
    | none =>
      change debit es w ≤ (n+1)*C
      have hc := bound h
      rw [Nat.succ_mul]
      omega
    | some z =>
      obtain ⟨es',w'⟩ := z
      change debit es w + (meteredCore next debit n es' w').2 ≤ (n+1)*C
      have hs := ih es' w' (stable h hn)
      have hc := bound h
      rw [Nat.succ_mul]
      omega

theorem metered_scan_le [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (debit : List (Entry A) → Word A → ℕ)
    {N C : ℕ} (bound : ∀ {es w}, Invariant s (blockLength A S) es → w.length≤N →
        debit es w≤C) (fuel : ℕ) (es : List (Entry A)) (w : Word A)
    (he : Invariant s (blockLength A S) es) (hw : w.length≤N) :
    (meteredCore (step s) debit fuel es w).2 ≤ fuel*C := by
  let Good (es : List (Entry A)) (w : Word A) :=
    Invariant s (blockLength A S) es ∧ w.length≤N
  have hs {es w es' w'} (h : Good es w) (hstep : step s es w=some (es',w')) : Good es' w' :=
    ⟨(step_correct s h.1 hstep).1,(step_tail_lt s hstep).le.trans h.2⟩
  exact meteredCore_le (step s) debit (Good:=Good) hs (fun h => bound h.1 h.2) fuel es w ⟨he,hw⟩

end P13.Collect
