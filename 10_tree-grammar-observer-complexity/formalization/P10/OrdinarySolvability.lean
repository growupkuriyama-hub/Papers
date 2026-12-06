import P10.SemigroupDichotomy
import P10.CancellativeLayer

namespace P10

/-- Term-polynomial syntax for any ranked signature. Variables may repeat. -/
inductive RankedPolynomial (S : Signature.{0}) (A H : Type) : Type
  | param (p : A)
  | var (i : H)
  | node (f : S.Symbol) (cs : Fin (S.arity f) → RankedPolynomial S A H)

def RankedPolynomial.value {S : Signature.{0}} {A H : Type} (a : Algebra S A)
    (v : H → A) : RankedPolynomial S A H → A
  | .param p => p
  | .var i => v i
  | .node f cs => a.op f (fun i => (cs i).value a v)

def RankedPolynomial.rename {S : Signature.{0}} {A H K : Type} (g : H → K) :
    RankedPolynomial S A H → RankedPolynomial S A K
  | .param p => .param p
  | .var i => .var (g i)
  | .node f cs => .node f (fun i => (cs i).rename g)

@[simp] theorem RankedPolynomial.value_rename {S : Signature.{0}} {A H K : Type}
    (a : Algebra S A) (g : H → K) (v : K → A) (p : RankedPolynomial S A H) :
    (p.rename g).value a v = p.value a (v ∘ g) := by
  induction p <;> simp [RankedPolynomial.rename,RankedPolynomial.value, *]

def LinearPolynomial.toRanked {S : Signature.{0}} {A H : Type} :
    LinearPolynomial S A H → RankedPolynomial S A H
  | .param p => .param p
  | .hole => .var PUnit.unit
  | .fork f cs => .node f (fun i => ((cs i).toRanked).rename (Sigma.mk i))

@[simp] theorem LinearPolynomial.value_toRanked {S : Signature.{0}} {A H : Type}
    (a : Algebra S A) (p : LinearPolynomial S A H) (v : H → A) :
    p.toRanked.value a v = p.value a v := by
  induction p <;> simp [LinearPolynomial.toRanked,LinearPolynomial.value,RankedPolynomial.value,
    Function.comp_def, *]

/-- The term condition C(above,above;below), with parameters and repeated variables. -/
def RankedCentral {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (below above : A → A → Prop) : Prop :=
  ∀ (H : Type) [Fintype H] [DecidableEq H] (t : RankedPolynomial S A H) (U : Finset H)
    (v v' w w' : H → A),
    (∀ i, above (v i) (v' i)) → (∀ i, above (w i) (w' i)) →
    below (t.value a (fun i => if i ∈ U then w i else v i))
      (t.value a (fun i => if i ∈ U then w' i else v i)) →
    below (t.value a (fun i => if i ∈ U then w i else v' i))
      (t.value a (fun i => if i ∈ U then w' i else v' i))

theorem RankedCentral.linearAbelian {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e : ObserverCongruence a) (h : RankedCentral a Eq e.eqv.r) :
    e.LinearAbelian := by
  intro H _ _ t U base v v' w w' hv hv' hw hw'
  simpa using h H t.toRanked U v v' w w'
    (fun i => e.eqv.trans (e.eqv.symm (hv i)) (hv' i))
    (fun i => e.eqv.trans (e.eqv.symm (hw i)) (hw' i))

def ObserverCongruence.Refines {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e d : ObserverCongruence a) : Prop :=
  ∀ x y, e.eqv.r x y → d.eqv.r x y

theorem ObserverCongruence.Refines.trans {S : Signature.{0}} {A : Type}
    {a : Algebra S A} {e d c : ObserverCongruence a} (h₁ : e.Refines d) (h₂ : d.Refines c) :
    e.Refines c := fun _ _ h => h₂ _ _ (h₁ _ _ h)

noncomputable def ObserverCongruence.factor {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e d : ObserverCongruence a) (he : e.Refines d) :
    ObserverCongruence e.quotAlg where
  eqv := ⟨fun q q' => d.eqv.r q.out q'.out,
    ⟨fun _ => d.eqv.refl _,fun h => d.eqv.symm h,fun h h' => d.eqv.trans h h'⟩⟩
  compatible := by
    intro f v w h
    have hv : e.eqv.r (e.quotAlg.op f v).out (a.op f (fun i => (v i).out)) :=
      e.toQuot_eq.mp (Quotient.out_eq (e.quotAlg.op f v))
    have hw : e.eqv.r (e.quotAlg.op f w).out (a.op f (fun i => (w i).out)) :=
      e.toQuot_eq.mp (Quotient.out_eq (e.quotAlg.op f w))
    exact d.eqv.trans (he _ _ hv) (d.eqv.trans (d.compatible f _ _ h) (d.eqv.symm (he _ _ hw)))

theorem ObserverCongruence.factor_toQuot {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e d : ObserverCongruence a) (he : e.Refines d) (x y : A) :
    (e.factor d he).eqv.r (e.toQuot x) (e.toQuot y) ↔ d.eqv.r x y := by
  have hx := he _ _ (e.toQuot_eq.mp (Quotient.out_eq (e.toQuot x)))
  have hy := he _ _ (e.toQuot_eq.mp (Quotient.out_eq (e.toQuot y)))
  exact ⟨fun h => d.eqv.trans (d.eqv.symm hx) (d.eqv.trans h hy),
    fun h => d.eqv.trans hx (d.eqv.trans h (d.eqv.symm hy))⟩

def RankedPolynomial.mapParams {S : Signature.{0}} {A B H : Type} (g : A → B) :
    RankedPolynomial S A H → RankedPolynomial S B H
  | .param p => .param (g p)
  | .var i => .var i
  | .node f cs => .node f (fun i => (cs i).mapParams g)

theorem RankedPolynomial.value_toQuot {S : Signature.{0}} {A H : Type}
    {a : Algebra S A} (e : ObserverCongruence a) (p : RankedPolynomial S A H) (v : H → A) :
    (p.mapParams e.toQuot).value e.quotAlg (fun i => e.toQuot (v i)) = e.toQuot (p.value a v) := by
  induction p with
  | param _ => rfl
  | var _ => rfl
  | node f cs ih => simp only [RankedPolynomial.mapParams,RankedPolynomial.value,ih,e.op_toQuot]

theorem RankedPolynomial.mapParams_section {S : Signature.{0}} {A B H : Type}
    (f : A → B) (g : B → A) (h : ∀ x, f (g x) = x) (p : RankedPolynomial S B H) :
    (p.mapParams g).mapParams f = p := by
  induction p with
  | param _ => simp [RankedPolynomial.mapParams,h]
  | var _ => rfl
  | node f cs ih => simp only [RankedPolynomial.mapParams,ih]

theorem RankedCentral.factor {S : Signature.{0}} {A : Type}
    {a : Algebra S A} {d c : ObserverCongruence a} (h : RankedCentral a d.eqv.r c.eqv.r)
    (e : ObserverCongruence a) (ed : e.Refines d) (ec : e.Refines c) :
    RankedCentral e.quotAlg (e.factor d ed).eqv.r (e.factor c ec).eqv.r := by
  intro H _ _ p U v v' w w' hv hw hp
  let p' := p.mapParams (fun x => x.out)
  have he (x y : H → Quotient e.eqv) :
      e.toQuot (p'.value a (fun i => if i ∈ U then (y i).out else (x i).out)) =
        p.value e.quotAlg (fun i => if i ∈ U then y i else x i) := by
    rw [← RankedPolynomial.value_toQuot]
    rw [show p'.mapParams e.toQuot = p from RankedPolynomial.mapParams_section e.toQuot (fun q => q.out) (fun q => Quotient.out_eq q) p]
    congr 1
    funext i
    by_cases hi : i ∈ U <;> simpa only [hi,if_true,if_false] using (Quotient.out_eq (if i ∈ U then y i else x i))
  rw [←he v w,←he v w'] at hp
  rw [←he v' w,←he v' w']
  apply (e.factor_toQuot d ed _ _).mpr
  exact h H p' U (fun i => (v i).out) (fun i => (v' i).out) (fun i => (w i).out)
    (fun i => (w' i).out) hv hw ((e.factor_toQuot d ed _ _).mp hp)


section
variable {S : Signature.{0}} {A : Type} {a : Algebra S A}

def ObserverCongruence.IsZero (d : ObserverCongruence a) : Prop :=
  ∀ x y, d.eqv.r x y → x = y

def ObserverCongruence.IsTotal (d : ObserverCongruence a) : Prop :=
  ∀ x y, d.eqv.r x y

inductive OrdinaryDescent (a : Algebra S A) :
    ObserverCongruence a → ObserverCongruence a → Nat → Prop
  | nil (d) : OrdinaryDescent a d d 0
  | step {high mid low n} (hm : mid.Refines high)
      (hcen : RankedCentral a mid.eqv.r high.eqv.r) (tail : OrdinaryDescent a mid low n) :
      OrdinaryDescent a high low (n+1)

theorem OrdinaryDescent.refines {high low : ObserverCongruence a} {n : Nat}
    (h : OrdinaryDescent a high low n) : low.Refines high := by
  induction h with
  | nil => exact fun _ _ h => h
  | step h _ _ ih => exact ih.trans h

theorem OrdinaryDescent.splitLast {high low : ObserverCongruence a} {n : Nat}
    (h : OrdinaryDescent a high low (n+1)) :
    ∃ mid, OrdinaryDescent a high mid n ∧ low.Refines mid ∧ RankedCentral a low.eqv.r mid.eqv.r := by
  induction n generalizing high low with
  | zero =>
    cases h with
    | step hm hc tail =>
      cases tail with
      | nil => exact ⟨_,.nil _,hm,hc⟩
  | succ n ih =>
    cases h with
    | step hm hc tail =>
      obtain ⟨mid,hmid,hm',hc'⟩ := ih tail
      exact ⟨mid,.step hm hc hmid,hm',hc'⟩

theorem OrdinaryDescent.factor {e high low : ObserverCongruence a} {n : Nat}
    (h : OrdinaryDescent a high low n) (he : e.Refines low) :
    OrdinaryDescent e.quotAlg (e.factor high (he.trans h.refines)) (e.factor low he) n := by
  induction h with
  | nil => exact .nil _
  | @step high mid low n hm hc tail ih =>
    refine OrdinaryDescent.step (mid := e.factor mid (he.trans tail.refines)) ?_ (hc.factor e _ _) (ih he)
    exact fun x y h => hm x.out y.out h

theorem RankedCentral.zero_linearAbelian {low mid : ObserverCongruence a}
    (hz : low.IsZero) (hc : RankedCentral a low.eqv.r mid.eqv.r) : mid.LinearAbelian := by
  apply RankedCentral.linearAbelian mid
  intro H _ _ t U v v' w w' hv hw he
  apply hz
  apply hc H t U v v' w w' hv hw
  rw [he]

theorem OrdinaryDescent.sequentialTower [Finite A] {high low : ObserverCongruence a} {n s : Nat}
    (h : OrdinaryDescent a high low n) (ht : high.IsTotal) (hz : low.IsZero)
    (hcard : Nat.card A ≤ s) : SequentialTower S s A a n := by
  induction n generalizing A a with
  | zero =>
    cases h with
    | nil => exact .top ⟨fun x y => hz x y (ht x y)⟩
  | succ n ih =>
    obtain ⟨mid,hmid,_,hc⟩ := h.splitLast
    letI : Finite (Quotient mid.eqv) := Finite.of_surjective mid.toQuot mid.toQuot_surjective
    have hq : Nat.card (Quotient mid.eqv) ≤ s :=
      (Finite.card_le_of_surjective mid.toQuot mid.toQuot_surjective).trans hcard
    have hs (p : A) : Nat.card {q : A // mid.eqv.r p q} ≤ s :=
      (Finite.card_le_of_injective Subtype.val Subtype.val_injective).trans hcard
    refine .layer mid (hc.zero_linearAbelian hz).sequential hs (ih (hmid.factor (fun _ _ h => h)) ?_ ?_ hq)
    · exact fun x y => ht x.out y.out
    · intro x y hh
      exact (Quotient.out_eq x).symm.trans ((mid.toQuot_eq.mpr hh).trans (Quotient.out_eq y))

end


section
variable {S : Signature.{0}} {A : Type} {a : Algebra S A}

theorem RankedPolynomial.value_congruent (p : RankedPolynomial S A H)
    (d : ObserverCongruence a) (v w : H → A) (h : ∀ i, d.eqv.r (v i) (w i)) :
    d.eqv.r (p.value a v) (p.value a w) := by
  induction p with
  | param _ => exact d.eqv.refl _
  | var i => exact h i
  | node f cs ih => exact d.compatible f _ _ ih

theorem RankedCentral.self (d : ObserverCongruence a) : RankedCentral a d.eqv.r d.eqv.r := by
  intro H _ _ p U v v' w w' hv hw _
  apply p.value_congruent d
  intro i
  by_cases hi : i ∈ U
  · simpa [hi] using hw i
  · simp only [if_neg hi]
    exact d.eqv.refl (v' i)

/-- The diagonal commutator is the least congruence satisfying the ordinary term condition. -/
def ObserverCongruence.diagonalCommutator (d : ObserverCongruence a) : ObserverCongruence a where
  eqv :=
    ⟨fun x y => ∀ e : ObserverCongruence a, RankedCentral a e.eqv.r d.eqv.r → e.eqv.r x y,
      ⟨fun x e _ => e.eqv.refl x,fun h e he => e.eqv.symm (h e he),
        fun h h' e he => e.eqv.trans (h e he) (h' e he)⟩⟩
  compatible f v w h e he := e.compatible f v w (fun i => h i e he)

theorem ObserverCongruence.diagonalCommutator_central (d : ObserverCongruence a) :
    RankedCentral a d.diagonalCommutator.eqv.r d.eqv.r := by
  intro H _ _ p U v v' w w' hv hw hp e he
  exact he H p U v v' w w' hv hw (hp e he)

theorem ObserverCongruence.diagonalCommutator_le (d : ObserverCongruence a) :
    d.diagonalCommutator.Refines d := fun _ _ h => h d (RankedCentral.self d)

theorem ObserverCongruence.diagonalCommutator_mono {d e : ObserverCongruence a}
    (h : d.Refines e) : d.diagonalCommutator.Refines e.diagonalCommutator := by
  intro x y hxy b hb
  apply hxy
  intro H _ _ p U v v' w w' hv hw he
  exact hb H p U v v' w w' (fun i => h _ _ (hv i)) (fun i => h _ _ (hw i)) he

def ObserverCongruence.derived (d : ObserverCongruence a) : Nat → ObserverCongruence a
  | 0 => d
  | n+1 => d.diagonalCommutator.derived n

theorem ObserverCongruence.derived_descent (d : ObserverCongruence a) (n : Nat) :
    OrdinaryDescent a d (d.derived n) n := by
  induction n generalizing d with
  | zero => exact .nil d
  | succ n ih => exact .step d.diagonalCommutator_le d.diagonalCommutator_central (ih d.diagonalCommutator)

theorem ObserverCongruence.derived_mono {d e : ObserverCongruence a} (he : d.Refines e) (n : Nat) :
    (d.derived n).Refines (e.derived n) := by
  induction n generalizing d e with
  | zero => exact he
  | succ n ih => exact ih (ObserverCongruence.diagonalCommutator_mono he)

theorem OrdinaryDescent.derived_refines {high low : ObserverCongruence a} {n : Nat}
    (h : OrdinaryDescent a high low n) : (high.derived n).Refines low := by
  induction h with
  | nil => exact fun _ _ r => r
  | @step high mid low n _ hc tail ih =>
    exact ((ObserverCongruence.derived_mono
      (show high.diagonalCommutator.Refines mid from fun _ _ r => r mid hc) n)).trans ih

def OrdinarySolvable (a : Algebra S A) : Prop :=
  ∃ n, ((ObserverCongruence.total a).derived n).IsZero

theorem ordinarySolvable_iff_descent :
    OrdinarySolvable a ↔ ∃ n low, OrdinaryDescent a (ObserverCongruence.total a) low n ∧ low.IsZero := by
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,_,(ObserverCongruence.total a).derived_descent n,hn⟩
  · rintro ⟨n,low,h,hz⟩
    exact ⟨n,fun x y r => hz x y (h.derived_refines x y r)⟩

theorem OrdinarySolvable.typedThickness_bound [Fintype A] [Fintype Q]
    (g : RTG S Q) (d : ObserverCongruence a) (hT : d.IsTotal) (n : Nat) (h : (d.derived n).IsZero)
    (r s : Nat) (hs : Fintype.card A ≤ s) (hAr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    g.typedThickness a ≤ towerBudget r s (Fintype.card Q * Fintype.card A) g.ordinaryThickness n := by
  have ht := (d.derived_descent n).sequentialTower hT h (by simpa only [Nat.card_eq_fintype_card] using hs)
  exact g.typedThickness_sequentialTower a r s (Fintype.card A) n ht hAr (le_refl _)

theorem OrdinarySolvable.sequentialTower [Finite A] (h : OrdinarySolvable a) {s : Nat}
    (hs : Nat.card A ≤ s) : ∃ n, SequentialTower S s A a n := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,((ObserverCongruence.total a).derived_descent n).sequentialTower (fun _ _ => trivial) hn hs⟩

theorem OrdinarySolvable.polynomialTyped [Fintype A] [Finite S.Symbol] (h : OrdinarySolvable a)
    (r : Nat) (hr : 1 ≤ r) (hAr : ∀ f, S.arity f ≤ r) : PolynomialTyped a := by
  obtain ⟨_,hT⟩ := h.sequentialTower (le_refl (Nat.card A))
  exact hT.polynomialTyped r hr hAr

end
end P10
