import P10.IndexedObserverCost

namespace P10

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def meteredGroundRAM (a : Algebra S A) (L : ObserverLayout S A) (r : Nat) :
    Nat → BoolMemory (Fintype.card A) × Nat
  | 0 => (memFill L.carrier (fun _ => false), Fintype.card A)
  | k+1 =>
    let old := meteredGroundRAM a L r k
    let writes := groundWrites a L old.1
    (memScatter L.carrier old.1 writes,old.2 + 2*Fintype.card A + (r+3)*writes.length)

omit [DecidableEq A] in
theorem meteredGroundRAM_fst (a : Algebra S A) (L : ObserverLayout S A) (r k : Nat) :
    (meteredGroundRAM a L r k).1 = groundRAM a L k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [meteredGroundRAM,groundRAM,ih]

omit [DecidableEq A] in
theorem meteredGroundRAM_bound (a : Algebra S A) (L : ObserverLayout S A) (r k : Nat)
    (hr : ∀ f, S.arity f ≤ r) :
    (meteredGroundRAM a L r k).2 ≤ Fintype.card A +
      k*(2*Fintype.card A+(r+3)*(Fintype.card S.Symbol*(max 2 (Fintype.card A))^r)) := by
  induction k with
  | zero => simp [meteredGroundRAM]
  | succ k ih =>
    have h := Nat.mul_le_mul_left (r+3) (groundWrites_length a L
      (meteredGroundRAM a L r k).1 r hr)
    have hh := Nat.add_le_add (Nat.add_le_add_right ih (2*Fintype.card A)) h
    simpa only [meteredGroundRAM,Nat.succ_mul,Nat.add_assoc] using hh

/-- Number of template checks before filtering. Counting only the accepted
moves would not bound the preprocessing work. -/
def templateProbes (S : Signature.{0}) [Fintype S.Symbol] (q : Nat) : Nat :=
  ∑ f : S.Symbol, S.arity f * q^(S.arity f)

theorem templateProbes_bound (r : Nat) (hr : ∀ f : S.Symbol, S.arity f ≤ r) (q : Nat) :
    templateProbes S q ≤ Fintype.card S.Symbol*r*(max 2 q)^r := by
  unfold templateProbes
  calc
    _ ≤ ∑ _ : S.Symbol, r * (max 2 q)^r := by
      apply Finset.sum_le_sum
      intro f _
      exact Nat.mul_le_mul (hr f) ((Nat.pow_le_pow_left (le_max_right _ _) _).trans
        (Nat.pow_le_pow_right ((by decide : 1 ≤ 2).trans (le_max_left _ _)) (hr f)))
    _ = _ := by simp [Nat.mul_assoc]

abbrev MoveProbe (S : Signature.{0}) (A : Type) :=
  Σ f : S.Symbol, Fin (S.arity f) × (Fin (S.arity f) → A)

def moveProbeList (M : ObserverLayout S A) : List (MoveProbe S A) :=
  (List.ofFn M.symbols.symm).flatMap (fun f =>
    (List.ofFn (fun j : Fin (S.arity f) => j)).flatMap (fun j =>
      (List.ofFn (M.tuples (S.arity f)).symm).map (fun v => ⟨f,(j,v)⟩)))

omit [DecidableEq A] in
theorem moveProbeList_length (M : ObserverLayout S A) :
    (moveProbeList M).length = templateProbes S (Fintype.card A) := by
  unfold moveProbeList templateProbes
  simp only [List.length_flatMap,List.map_ofFn,Function.comp_def,List.length_map,List.length_ofFn,
    List.sum_ofFn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact Equiv.sum_comp M.symbols.symm (fun f => S.arity f * (Fintype.card A)^(S.arity f))

def acceptProbe (a : Algebra S A) (M : ObserverLayout S A)
    (m : BoolMemory (Fintype.card A)) : MoveProbe S A → Option (A → A)
  | ⟨f,(j,v)⟩ =>
    if ∀ i, i ≠ j → memRead M.carrier m (v i) = true then
      some (basicContextMap a f j (fun i => v i.val))
    else none

omit [DecidableEq A] in
theorem indexedMoves_eq_probeFilter (a : Algebra S A) (M : ObserverLayout S A) :
    indexedMoves a M = (moveProbeList M).filterMap (acceptProbe a M (groundRAM a M (Fintype.card A))) := by
  simp only [indexedMoves,moveProbeList,List.filterMap_flatMap,List.filterMap_map,Function.comp_def,acceptProbe]

def meteredContextRAM (a : Algebra S A) (L : ObserverLayout S A) {k : Nat}
    (z x : Fin k → A) : Bool × Nat :=
  let addr := L.tuples k
  let moves := (indexedMoves a L).map (fun f (y : Fin k → A) => f ∘ y)
  let z' := memFill addr (fun y => decide (y=z))
  let out := meteredOrbitRounds addr moves z' ((Fintype.card A)^k)
  (memRead addr out.1 x,out.2)

theorem meteredContextRAM_exact (a : Algebra S A) (L : ObserverLayout S A) {k : Nat}
    (z x : Fin k → A) :
    meteredContextRAM a L z x =
      (contextRAM a L z x,scatterMemoryCost ((Fintype.card A)^k)
        (indexedMoves a L).length ((Fintype.card A)^k)) := by
  simp [meteredContextRAM,meteredOrbitRounds_exact,contextRAM]

def meteredCandidateTests (a : Algebra S A) (L : ObserverLayout S A) (r : Nat) :
    TwoValueCandidate S A → Nat
  | ((p,q),⟨f,((j,k),(v,(l,s)))⟩) =>
    let m := meteredGroundRAM a L r (Fintype.card A)
    let o₁ := meteredContextRAM a L (pairValues p q) l
    let o₂ := meteredContextRAM a L (pairValues p q) s
    let o₃ := meteredContextRAM a L (twoValueRootTable a f j k v l s) (fourAnswers p q)
    r+8 + 4*m.2 + 3*((r+3)*templateProbes S (Fintype.card A)) + (4*(r+1))*(o₁.2+o₂.2+o₃.2)

theorem meteredCandidateTests_bound (a : Algebra S A) (L : ObserverLayout S A) (r : Nat)
    (hr : ∀ f, S.arity f ≤ r) (x : TwoValueCandidate S A) :
    let q := Fintype.card A
    let e := Fintype.card S.Symbol * (max 2 q)^r
    let t := Fintype.card S.Symbol*r*(max 2 q)^r
    meteredCandidateTests a L r x ≤ r+8+4*indexedSetupCost q r e t+
      (12*(r+1))*scatterMemoryCost (q^4) t (q^4) := by
  rcases x with ⟨⟨p,q⟩,⟨f,⟨⟨j,k⟩,⟨v,⟨l,s⟩⟩⟩⟩⟩
  let n := Fintype.card A
  let t := Fintype.card S.Symbol*r*(max 2 n)^r
  simp only [meteredCandidateTests,meteredContextRAM_exact,indexedSetupCost]
  have hg := meteredGroundRAM_bound a L r n hr
  have ht := templateProbes_bound r hr n
  have hm : (indexedMoves a L).length ≤ t := by
    simpa only [t,n,Nat.mul_assoc] using indexedMoves_length a L r hr
  have h24 : n^2 ≤ n^4 := by
    by_cases h0 : n=0
    · simp [h0]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (by decide)
  have h₂ := scatterMemoryCost_mono _ _ _ _ h24 hm
  have h₄ := scatterMemoryCost_mono _ _ _ _ (le_refl (n^4)) hm
  have ho := Nat.mul_le_mul_left (4*(r+1)) (Nat.add_le_add (Nat.add_le_add h₂ h₂) h₄)
  have hc := Nat.add_le_add (Nat.mul_le_mul_left 4 hg)
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (r+3) ht))
  have hnonneg := Nat.zero_le ((r+3)*t)
  dsimp [t,n] at ho hc hnonneg ⊢
  nlinarith only [ho,hc,hnonneg]

def meteredIndexedSearch (a : Algebra S A) (L : ObserverLayout S A) (r : Nat) : Bool × Nat :=
  (indexedTwoValueAccepts a L,1 + ∑ x : TwoValueCandidate S A, meteredCandidateTests a L r x)

theorem meteredIndexedSearch_spec (a : Algebra S A) (L : ObserverLayout S A)
    (r : Nat) (hr : ∀ f, S.arity f ≤ r) :
    let q := Fintype.card A
    let m := Fintype.card S.Symbol
    let Q := max 2 q
    let K := 3 + (r+3)*m*(r+1)
    let C := r+8 + 4*K + (12*(r+1))*(20*(m*r+1))
    ((meteredIndexedSearch a L r).1 = true ↔ existsGroundTwoValueConjunction a) ∧
    (meteredIndexedSearch a L r).2 ≤ (1+m*r^2*C)*Q^(2*r+14) := by
  dsimp only
  refine ⟨indexedTwoValueAccepts_exact a L,?_⟩
  let q := Fintype.card A
  let m := Fintype.card S.Symbol
  let e := m*(max 2 q)^r
  let t := m*r*(max 2 q)^r
  have h : (meteredIndexedSearch a L r).2 ≤
      indexedRAMWork q r e t (Fintype.card (TwoValueCandidate S A)) := by
    unfold meteredIndexedSearch indexedRAMWork
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ : TwoValueCandidate S A,
          (r+8+4*indexedSetupCost q r e t+(12*(r+1))*scatterMemoryCost (q^4) t (q^4)) :=
        Finset.sum_le_sum (fun x _ => meteredCandidateTests_bound a L r hr x)
      _ = _ := by simp
  exact h.trans (indexedTwoValueCertified a L r hr).2.2.2

end
end P10
