import P10.TwoValueDecision

namespace P10

/-- Every tuple of choices in the exhaustive two-value search. For the
two distinguished child positions we allow unused entries in the side vector. -/
abbrev TwoValueCandidate (S : Signature.{0}) (A : Type) :=
  (A × A) × (Σ f : S.Symbol,
    (Fin (S.arity f) × Fin (S.arity f)) ×
    ((Fin (S.arity f) → A) × ((Fin 2 → A) × (Fin 2 → A))))

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def twoValueCandidateAccepts (a : Algebra S A) : TwoValueCandidate S A → Prop
  | ((p,q),⟨f,((j,k),(v,(L,R)))⟩) =>
    p ≠ q ∧ p ∈ finiteGround a ∧ q ∈ finiteGround a ∧ j ≠ k ∧
    (∀ t, t ≠ j → t ≠ k → v t ∈ finiteGround a) ∧
    L ∈ finiteContextOrbit a (pairValues p q) ∧
    R ∈ finiteContextOrbit a (pairValues p q) ∧
    fourAnswers p q ∈ finiteContextOrbit a (twoValueRootTable a f j k v L R)

def twoValueCandidateDecidable (a : Algebra S A) (x : TwoValueCandidate S A) :
    Decidable (twoValueCandidateAccepts a x) := by
  rcases x with ⟨⟨p,q⟩,⟨f,⟨⟨j,k⟩,⟨v,⟨L,R⟩⟩⟩⟩⟩
  unfold twoValueCandidateAccepts
  infer_instance

def twoValueBatchAccepts (a : Algebra S A) : Bool :=
  @decide _ (@Fintype.decidableExistsFintype (TwoValueCandidate S A)
    (twoValueCandidateAccepts a) (twoValueCandidateDecidable a) inferInstance)

theorem twoValueBatchAccepts_iff (a : Algebra S A) :
    twoValueBatchAccepts a = true ↔ existsGroundTwoValueConjunction a := by
  letI : Decidable (∃ x : TwoValueCandidate S A, twoValueCandidateAccepts a x) :=
    @Fintype.decidableExistsFintype _ _ (twoValueCandidateDecidable a) inferInstance
  unfold twoValueBatchAccepts
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨p,q⟩,⟨f,⟨⟨j,k⟩,⟨v,⟨L,R⟩⟩⟩⟩⟩,hne,hp,hq,hgood⟩
    have hs : twoValueSearch a p q := ⟨f,j,k,v,L,R,hgood⟩
    exact ⟨p,q,hne,(mem_finiteGround a p).mp hp,(mem_finiteGround a q).mp hq,
      (exactTwoValueContext_rel a p q hne).mp ((twoValueSearch_iff a p q).mp hs)⟩
  · rintro ⟨p,q,hne,hp,hq,hrel⟩
    have hs := (twoValueSearch_iff a p q).mpr ((exactTwoValueContext_rel a p q hne).mpr hrel)
    obtain ⟨f,j,k,v,L,R,hgood⟩ := hs
    exact ⟨((p,q),⟨f,((j,k),(v,(L,R)))⟩),hne,(mem_finiteGround a p).mpr hp,
      (mem_finiteGround a q).mpr hq,hgood⟩

omit [DecidableEq A] in
theorem twoValueCandidate_card_formula :
    Fintype.card (TwoValueCandidate S A) =
      (Fintype.card A * Fintype.card A) *
        ∑ f : S.Symbol, (S.arity f * S.arity f) *
          ((Fintype.card A)^(S.arity f) * ((Fintype.card A)^2 * (Fintype.card A)^2)) := by
  simp [TwoValueCandidate,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fun]

omit [DecidableEq A] in
theorem twoValueCandidate_card_bound (r : Nat) (hr : ∀ f : S.Symbol, S.arity f ≤ r) :
    Fintype.card (TwoValueCandidate S A) ≤
      (Fintype.card S.Symbol * r^2) * (max 2 (Fintype.card A))^(r+6) := by
  let q := Fintype.card A
  let Q := max 2 q
  have hq : q ≤ Q := le_max_right _ _
  have hQ : 1 ≤ Q := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  rw [twoValueCandidate_card_formula]
  change (q*q) * (∑ f : S.Symbol,
      (S.arity f * S.arity f) * (q^(S.arity f) * (q^2 * q^2))) ≤
    (Fintype.card S.Symbol * r^2) * Q^(r+6)
  have hh (f : S.Symbol) : (S.arity f * S.arity f) * (q^(S.arity f) * (q^2 * q^2)) ≤
      r^2 * (Q^r * (Q^2 * Q^2)) := by
    rw [pow_two r]
    apply Nat.mul_le_mul (Nat.mul_le_mul (hr f) (hr f))
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right hQ (hr f)))
      (Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (Nat.pow_le_pow_left hq _))
  calc
    _ ≤ Q^2 * (∑ _ : S.Symbol, r^2 * (Q^r * (Q^2 * Q^2))) :=
      Nat.mul_le_mul (by simpa only [pow_two] using Nat.mul_le_mul hq hq) (Finset.sum_le_sum fun f _ => hh f)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.pow_add]
      have h6 : Q^2 * (Q^2 * Q^2) = Q^6 := by rw [←Nat.pow_add,←Nat.pow_add]
      rw [←h6]
      simp only [Nat.cast_id]
      ring

end

/-- Full scans in the indexed orbit model: one state read per tuple per round,
and up to k coordinates for each attempted move. This is a model-level count,
not elapsed time for Lean's implementation of Finset. -/
def indexedOrbitWork (q g k : Nat) : Nat := q^k * q^k * (1+k*(1+g)) + 1

def indexedTwoValueWork (q g candidates : Nat) : Nat :=
  candidates * (1 + 2*indexedOrbitWork q g 2 + indexedOrbitWork q g 4)

theorem indexedOrbitWork_bound (q g k : Nat) (hk : k ≤ 4) :
    indexedOrbitWork q g k ≤ (6+4*g)*(max 2 q)^8 := by
  let Q := max 2 q
  have hQ : 1 ≤ Q := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have hp : q^k * q^k ≤ Q^8 := by
    rw [←Nat.pow_add]
    exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans (Nat.pow_le_pow_right hQ (by omega))
  have hp1 : 1 ≤ Q^8 := Nat.one_le_pow _ _ hQ
  have hfac : 1+k*(1+g) ≤ 5+4*g := by
    have h := Nat.mul_le_mul_right (1+g) hk
    omega
  unfold indexedOrbitWork
  calc
    _ ≤ Q^8*(5+4*g)+Q^8 := Nat.add_le_add (Nat.mul_le_mul hp hfac) hp1
    _ = _ := by ring

theorem indexedTwoValueWork_bound (q g candidates : Nat) :
    indexedTwoValueWork q g candidates ≤ candidates * (19+12*g)*(max 2 q)^8 := by
  have h₂ := indexedOrbitWork_bound q g 2 (by decide)
  have h₄ := indexedOrbitWork_bound q g 4 (by decide)
  have hq : 1 ≤ (max 2 q)^8 := Nat.one_le_pow _ _ ((by decide : 1 ≤ 2).trans (le_max_left _ _))
  unfold indexedTwoValueWork
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (max 2 q)^8 + 2*((6+4*g)*(max 2 q)^8) + (6+4*g)*(max 2 q)^8 :=
      Nat.add_le_add (Nat.add_le_add hq (Nat.mul_le_mul_left _ h₂)) h₄
    _ = _ := by ring


section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

theorem basicContextCatalogue_card_bound (a : Algebra S A)
    (r : Nat) (hr : ∀ f : S.Symbol, S.arity f ≤ r) :
    (basicContextCatalogue a).card ≤ Fintype.card S.Symbol * (r * (max 2 (Fintype.card A))^r) := by
  let q := Fintype.card A
  let Q := max 2 q
  have hq : q ≤ Q := le_max_right _ _
  have hQ : 1 ≤ Q := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  unfold basicContextCatalogue
  rw [←Finset.card_univ (α := S.Symbol)]
  apply Finset.card_biUnion_le_card_mul
  intro f _
  refine (Finset.card_biUnion_le_card_mul _ _ (Q^r) ?_).trans ?_
  · intro j _
    refine (Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))).trans ?_
    rw [Finset.card_univ,Fintype.card_fun]
    have hc : Fintype.card {i : Fin (S.arity f) // i ≠ j} ≤ S.arity f := by
      have hh := Fintype.card_le_of_injective
        (Subtype.val : {i : Fin (S.arity f) // i ≠ j} → Fin (S.arity f)) Subtype.val_injective
      rw [Fintype.card_fin] at hh
      exact hh
    exact (Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right hQ (hc.trans (hr f)))
  · rw [Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (hr f)

theorem indexedTwoValueWork_polynomial (a : Algebra S A)
    (r : Nat) (hr : ∀ f : S.Symbol, S.arity f ≤ r) :
    indexedTwoValueWork (Fintype.card A) (basicContextCatalogue a).card
        (Fintype.card (TwoValueCandidate S A)) ≤
      (Fintype.card S.Symbol * r^2 * (19+12*(Fintype.card S.Symbol*r))) *
        (max 2 (Fintype.card A))^(2*r+14) := by
  let Q := max 2 (Fintype.card A)
  let m := Fintype.card S.Symbol
  have hQ : 1 ≤ Q := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have hQr : 1 ≤ Q^r := Nat.one_le_pow _ _ hQ
  have hg := basicContextCatalogue_card_bound a r hr
  have hC : 19+12*(basicContextCatalogue a).card ≤ (19+12*(m*r))*Q^r := by
    calc
      _ ≤ 19+12*(m*(r*Q^r)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _
      _ ≤ 19*Q^r+12*(m*(r*Q^r)) :=
        Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left 19 hQr) _
      _ = _ := by ring
  calc
    _ ≤ Fintype.card (TwoValueCandidate S A) * (19+12*(basicContextCatalogue a).card)*Q^8 :=
      indexedTwoValueWork_bound _ _ _
    _ ≤ (m*r^2*Q^(r+6))*((19+12*(m*r))*Q^r)*Q^8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (twoValueCandidate_card_bound r hr) hC)
    _ = _ := by
      change m*r^2*Q^(r+6)*((19+12*(m*r))*Q^r)*Q^8 =
        (m*r^2*(19+12*(m*r)))*Q^(2*r+14)
      rw [show 2*r+14 = (r+6)+r+8 by omega, Nat.pow_add, Nat.pow_add]
      ring

end

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

/-- A round meter for the indexed set model. Each occupied tuple state is
read once, and each transformation is attempted once on that tuple. -/
def profiledOrbitRounds (a : Algebra S A) {k : Nat} (z : Finset (Fin k → A)) :
    Nat → Finset (Fin k → A) × Nat
  | 0 => (z,0)
  | n+1 =>
    let old := profiledOrbitRounds a z n
    (contextOrbitStep a old.1,
      old.2 + old.1.card * (1+k*(1+(basicContextCatalogue a).card)))

theorem profiledOrbitRounds_fst (a : Algebra S A) {k : Nat} (z : Finset (Fin k → A)) (n : Nat) :
    (profiledOrbitRounds a z n).1 = inflationStage (contextOrbitStep a) z n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [profiledOrbitRounds,inflationStage,ih]

theorem profiledOrbitRounds_snd_le (a : Algebra S A) {k : Nat} (z : Finset (Fin k → A)) (n : Nat) :
    (profiledOrbitRounds a z n).2 ≤
      n * ((Fintype.card A)^k * (1+k*(1+(basicContextCatalogue a).card))) := by
  induction n with
  | zero => simp [profiledOrbitRounds]
  | succ n ih =>
    have hc : (profiledOrbitRounds a z n).1.card ≤ (Fintype.card A)^k :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin])
    simpa only [profiledOrbitRounds,Nat.succ_mul] using
      Nat.add_le_add ih (Nat.mul_le_mul_right (1+k*(1+(basicContextCatalogue a).card)) hc)

theorem profiledOrbit_search (a : Algebra S A) {k : Nat} (z x : Fin k → A) :
    let out := profiledOrbitRounds a {z} ((Fintype.card A)^k)
    (x ∈ out.1 ↔ ∃ c : Context S, ∀ i, c.value a (z i) = x i) ∧
      out.2+1 ≤ indexedOrbitWork (Fintype.card A) (basicContextCatalogue a).card k := by
  dsimp only
  constructor
  · rw [profiledOrbitRounds_fst]
    have hc : (Fintype.card A)^k = Fintype.card (Fin k → A) := by
      rw [Fintype.card_fun,Fintype.card_fin]
    rw [hc]
    exact mem_finiteContextOrbit a z x
  · rw [indexedOrbitWork,Nat.mul_assoc]
    exact Nat.add_le_add_right (profiledOrbitRounds_snd_le a {z} _) 1

end

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def twoValueProbeWork (a : Algebra S A) : TwoValueCandidate S A → Nat
  | ((p,q),⟨f,((j,k),(v,(L,R)))⟩) =>
    let a₂ := (profiledOrbitRounds a {pairValues p q} ((Fintype.card A)^2)).2 + 1
    let a₄ := (profiledOrbitRounds a {twoValueRootTable a f j k v L R} ((Fintype.card A)^4)).2 + 1
    1 + 2*a₂ + a₄

def twoValueProfile (a : Algebra S A) : Bool × Nat :=
  (twoValueBatchAccepts a, ∑ x : TwoValueCandidate S A, twoValueProbeWork a x)

theorem twoValueProfile_spec (a : Algebra S A) (r : Nat) (hr : ∀ f : S.Symbol, S.arity f ≤ r) :
    ((twoValueProfile a).1 = true ↔ existsGroundTwoValueConjunction a) ∧
    (twoValueProfile a).2 ≤
      (Fintype.card S.Symbol * r^2 * (19+12*(Fintype.card S.Symbol*r))) *
        (max 2 (Fintype.card A))^(2*r+14) := by
  refine ⟨twoValueBatchAccepts_iff a,?_⟩
  let q := Fintype.card A
  let g := (basicContextCatalogue a).card
  have h (x : TwoValueCandidate S A) :
      twoValueProbeWork a x ≤ 1+2*indexedOrbitWork q g 2+indexedOrbitWork q g 4 := by
    rcases x with ⟨⟨p,q'⟩,⟨f,⟨⟨j,k⟩,⟨v,⟨L,R⟩⟩⟩⟩⟩
    exact Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (profiledOrbit_search a (pairValues p q') (pairValues p q')).2) _)
      (profiledOrbit_search a (twoValueRootTable a f j k v L R) (fourAnswers p q')).2
  have H : (twoValueProfile a).2 ≤ indexedTwoValueWork q g (Fintype.card (TwoValueCandidate S A)) := by
    unfold twoValueProfile indexedTwoValueWork
    calc
      _ ≤ ∑ _ : TwoValueCandidate S A, (1+2*indexedOrbitWork q g 2+indexedOrbitWork q g 4) :=
        Finset.sum_le_sum (fun x _ => h x)
      _ = _ := by simp
  exact H.trans (indexedTwoValueWork_polynomial a r hr)

end
end P10
