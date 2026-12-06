import P10.ThreeCorpus.AllCaps

namespace P10

theorem CancellationBound.polynomialTyped {S : Signature.{0}} {A : Type}
    [Finite S.Symbol] [Fintype A] {a : Algebra S A} {κ : Nat}
    (hc : CancellationBound a κ) (r : Nat) (hr : ∀ f, S.arity f ≤ r) :
    PolynomialTyped a := by
  let c := 1+r
  let Qn := Fintype.card A
  let d := 1+(r-1)*c
  refine ⟨c+(κ-1)*Qn*d,2,?_⟩
  intro Q iQ g hp
  let b := g.grammarSize+g.ordinaryThickness+1
  let T := 1+r*g.ordinaryThickness
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hm : Fintype.card Q ≤ b := (g.states_le_ruleCount hp).trans
    (g.ruleCount_le_grammarSize.trans (by dsimp [b]; omega))
  have hμ : (g.realizedPairs a).card ≤ b*Qn :=
    (g.realizedPairs_card_le a).trans (Nat.mul_le_mul_right _ hm)
  have hT : T ≤ c*b := by
    calc
      _ ≤ b+r*b := Nat.add_le_add hb (Nat.mul_le_mul_left _ (by dsimp [b]; omega))
      _ = _ := by dsimp only [c]; ring
  have hd : 1+(r-1)*T ≤ d*b := by
    calc
      _ ≤ b+(r-1)*(c*b) := Nat.add_le_add hb (Nat.mul_le_mul_left _ hT)
      _ = _ := by dsimp only [d]; ring
  have hB := g.typedThickness_of_cancellation a r κ hp (fun _ f _ _ => hr f) hc
  calc
    _ ≤ T+(κ-1)*(g.realizedPairs a).card*(1+(r-1)*T) := hB
    _ ≤ c*b+(κ-1)*(b*Qn)*(d*b) :=
      Nat.add_le_add hT (Nat.mul_le_mul (Nat.mul_le_mul_left _ hμ) hd)
    _ ≤ c*(b*b)+(κ-1)*(b*Qn)*(d*b) := Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left b hb)) _
    _ = _ := by change _ = _ * b^2; ring

theorem ThreeLower.capCatalog_polynomial (n : Nat) (h : n ∈ ThreeLower.capCodes) :
    PolynomialTyped (namedBinaryObserver (ThreeLower.table n)) :=
  (ThreeLower.capCatalog_verified.2 n h).2.polynomialTyped 2 semigroupSignature_arity_le

theorem ThreeLower.capCatalog_characteristic (n : Nat) (h : n ∈ ThreeLower.capCodes) :
    PolynomialCharacteristic (namedBinaryObserver (ThreeLower.table n))
      (Reconstruction.output (namedBinaryObserver (ThreeLower.table n))) :=
  (ThreeLower.capCatalog_polynomial n h).characteristic 2 semigroupSignature_arity_le

end P10
