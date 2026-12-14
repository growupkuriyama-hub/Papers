import P13.ExchangeAsymptotic

open P13.OneHole

private def q (i : Fin 3) : ℤ := 3*(i.val : ℤ)-5

-- Sites can straddle zero. Translating to natural coordinates
-- preserves all spacings, not only the difference of the endpoints.
example : ∃ pos : Fin 3→ℕ, StrictMono pos ∧ pos 2-pos 0=6 ∧ pos 1-pos 0=3 := by
  have hq : StrictMono q := by
    intro i j hij
    have h : i.val<j.val := hij
    unfold q
    omega
  obtain ⟨pos,h,hd⟩ := shift_integer_sites q hq
  exact ⟨pos,h,(hd 0 2).trans (by decide),(hd 0 1).trans (by decide)⟩

-- The corrected statement covers one site at zero allowances.
example : 1 ≤ (1+225*(1 : ℕ).choose 3)*1*(0+0+1)^2 :=
  exchange_corrected_envelope 1 1 1 0 0 (by decide) (by decide)
