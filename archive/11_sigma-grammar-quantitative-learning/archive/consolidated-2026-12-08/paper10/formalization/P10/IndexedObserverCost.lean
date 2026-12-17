import P10.IndexedObserverSetup

namespace P10

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem indexedMoves_length (a : Algebra S A) (L : ObserverLayout S A)
    (r : Nat) (hr : ∀ f : S.Symbol, S.arity f ≤ r) :
    (indexedMoves a L).length ≤ Fintype.card S.Symbol *
      (r*(max 2 (Fintype.card A))^r) := by
  let Q := max 2 (Fintype.card A)
  have hQ : 1 ≤ Q := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  unfold indexedMoves
  simp only [List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin (Fintype.card S.Symbol), r*Q^r := by
      apply Finset.sum_le_sum
      intro i _
      let f := L.symbols.symm i
      have h : (∑ j : Fin (S.arity f), ((List.ofFn (L.tuples (S.arity f)).symm).filterMap
          (fun v => if ∀ (t : Fin (S.arity f)), t ≠ j →
            memRead L.carrier (groundRAM a L (Fintype.card A)) (v t) = true
            then some (basicContextMap a f j fun u => v u.val) else none)).length) ≤ r*Q^r := by
        calc
          _ ≤ ∑ _ : Fin (S.arity f), Q^r := by
            apply Finset.sum_le_sum
            intro j _
            refine (List.length_filterMap_le _ _).trans ?_
            rw [List.length_ofFn]
            exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
              (Nat.pow_le_pow_right hQ (hr f))
          _ = S.arity f * Q^r := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (hr f)
      exact h
    _ = _ := by simp [Q]

end

/-- Fixed-table word-RAM work to clear the ground array, run q ground
rounds, and enumerate the basic move recipes. e is an upper bound on
the ground recipes per round, t an upper bound on the move recipes. -/
def indexedSetupCost (q r e t : Nat) : Nat :=
  q + q*(2*q + (r+3)*e) + (r+3)*t

/-- Indexed scan budget, allowing recomputation of all three context
orbits and of setup four times for every candidate. The coefficient on
orbit work also pays for address encoding and transition table lookups
on tuples of width at most four. -/
def indexedRAMWork (q r e t candidates : Nat) : Nat :=
  1 + candidates * (r+8 + 4*indexedSetupCost q r e t +
    (12*(r+1))*scatterMemoryCost (q^4) t (q^4))

theorem scatterMemoryCost_mono (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) :
    scatterMemoryCost a c a ≤ scatterMemoryCost b d b := by
  unfold scatterMemoryCost
  exact Nat.add_le_add hab (Nat.mul_le_mul hab
    (Nat.add_le_add (Nat.mul_le_mul_left _ hab)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hab hcd))))

theorem indexedRAMWork_polynomial (q r m e t c : Nat)
    (he : e ≤ m*(max 2 q)^r) (ht : t ≤ m*r*(max 2 q)^r)
    (hc : c ≤ m*r^2*(max 2 q)^(r+6)) :
    let K := 3 + (r+3)*m*(r+1)
    let C := r+8 + 4*K + (12*(r+1))*(20*(m*r+1))
    indexedRAMWork q r e t c ≤ (1+m*r^2*C)*(max 2 q)^(2*r+14) := by
  dsimp only
  let Q := max 2 q
  let K := 3+(r+3)*m*(r+1)
  let C := r+8+4*K+(12*(r+1))*(20*(m*r+1))
  have hq : q ≤ Q := le_max_right _ _
  have hQ : 1 ≤ Q := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have hpow (x y : Nat) (h : x ≤ y) : Q^x ≤ Q^y := Nat.pow_le_pow_right hQ h
  have hp1 (x : Nat) : 1 ≤ Q^x := Nat.one_le_pow _ _ hQ
  have hs : indexedSetupCost q r e t ≤ K*Q^(r+2) := by
    unfold indexedSetupCost
    have h₁ : q ≤ Q^(r+2) := hq.trans (by simpa using hpow 1 (r+2) (by omega))
    have h₂ : q*q ≤ Q^(r+2) := by
      exact (Nat.mul_le_mul hq hq).trans (by simpa [Nat.pow_two] using hpow 2 (r+2) (by omega))
    have h₃ : q*((r+3)*e) ≤ ((r+3)*m)*Q^(r+2) := by
      calc
        _ ≤ Q*((r+3)*(m*Q^r)) := Nat.mul_le_mul hq (Nat.mul_le_mul_left _ he)
        _ = ((r+3)*m)*Q^(r+1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ _ (by omega))
    have h₄ : (r+3)*t ≤ ((r+3)*(m*r))*Q^(r+2) := by
      calc
        _ ≤ (r+3)*(m*r*Q^r) := Nat.mul_le_mul_left _ ht
        _ = ((r+3)*(m*r))*Q^r := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ _ (by omega))
    calc
      _ = q+2*(q*q)+q*((r+3)*e)+(r+3)*t := by ring
      _ ≤ Q^(r+2)+2*Q^(r+2)+((r+3)*m)*Q^(r+2)+((r+3)*(m*r))*Q^(r+2) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ (Nat.mul_le_mul_left 2 h₂)) h₃) h₄
      _ = _ := by dsimp [K]; ring
  have ho : scatterMemoryCost (q^4) t (q^4) ≤ (20*(m*r+1))*Q^(r+8) := by
    have ha : q^4+1 ≤ 2*Q^4 := by
      rw [two_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left hq _) (hp1 4)
    have hb : t+1 ≤ (m*r+1)*Q^r := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add ht (hp1 r)
    calc
      _ ≤ 5*(q^4+1)^2*(t+1) := scatterMemoryCost_bound _ _
      _ ≤ 5*(2*Q^4)^2*((m*r+1)*Q^r) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)) hb
      _ = _ := by rw [Nat.pow_add]; ring
  have hp : r+8 + 4*indexedSetupCost q r e t +
      (12*(r+1))*scatterMemoryCost (q^4) t (q^4) ≤ C*Q^(r+8) := by
    have h₁ : r+8 ≤ (r+8)*Q^(r+8) := by simpa using Nat.mul_le_mul_left (r+8) (hp1 _)
    have h₂ := hs.trans (Nat.mul_le_mul_left K (hpow (r+2) (r+8) (by omega)))
    calc
      _ ≤ (r+8)*Q^(r+8) + 4*(K*Q^(r+8)) + (12*(r+1))*((20*(m*r+1))*Q^(r+8)) :=
        Nat.add_le_add (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)) (Nat.mul_le_mul_left _ ho)
      _ = _ := by dsimp [C]; ring
  unfold indexedRAMWork
  calc
    _ ≤ Q^(2*r+14) + (m*r^2*Q^(r+6))*(C*Q^(r+8)) :=
      Nat.add_le_add (hp1 _) (Nat.mul_le_mul hc hp)
    _ = _ := by
      rw [show 2*r+14=(r+6)+(r+8) by omega,Nat.pow_add]
      ring


/-- The indexed two-value test and its conservative work certificate, for
a fixed-table word-RAM with unit indexed reads and writes. -/
theorem indexedTwoValueCertified {S : Signature.{0}} {A : Type}
    [Fintype S.Symbol] [Fintype A] [DecidableEq A] (a : Algebra S A) (L : ObserverLayout S A)
    (r : Nat) (hr : ∀ f, S.arity f ≤ r) :
    let q := Fintype.card A
    let m := Fintype.card S.Symbol
    let Q := max 2 q
    let K := 3 + (r+3)*m*(r+1)
    let C := r+8 + 4*K + (12*(r+1))*(20*(m*r+1))
    (indexedTwoValueAccepts a L = true ↔ existsGroundTwoValueConjunction a) ∧
    (∀ s, (groundWrites a L s).length ≤ m*Q^r) ∧
    (indexedMoves a L).length ≤ m*r*Q^r ∧
    indexedRAMWork q r (m*Q^r) (m*r*Q^r) (Fintype.card (TwoValueCandidate S A)) ≤
      (1+m*r^2*C)*Q^(2*r+14) := by
  dsimp only
  refine ⟨indexedTwoValueAccepts_exact a L,fun s => groundWrites_length a L s r hr,?_,?_⟩
  · simpa only [Nat.mul_assoc] using indexedMoves_length a L r hr
  · exact indexedRAMWork_polynomial _ _ _ _ _ _ (le_refl _) (le_refl _) (twoValueCandidate_card_bound r hr)

end P10
