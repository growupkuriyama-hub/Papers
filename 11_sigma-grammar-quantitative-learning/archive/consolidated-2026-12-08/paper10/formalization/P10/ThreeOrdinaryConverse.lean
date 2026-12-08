import P10.ThreeOrdinaryCatalog

namespace P10

def BinaryPolynomial.rename {A H K : Type} (f : H → K) :
    BinaryPolynomial A H → BinaryPolynomial A K
  | .param a => .param a
  | .var i => .var (f i)
  | .fork l r => .fork (l.rename f) (r.rename f)

@[simp] theorem BinaryPolynomial.value_rename {A H K : Type} (m : A → A → A)
    (f : H → K) (v : K → A) (t : BinaryPolynomial A H) :
    (t.rename f).value m v = t.value m (fun i => v (f i)) := by
  induction t <;> simp [BinaryPolynomial.rename,BinaryPolynomial.value, *]

noncomputable def LinearPolynomial.toBinaryPolynomial {A N H : Type}
    (a : Algebra (semigroupSignature N) A) (t : LinearPolynomial (semigroupSignature N) A H) :
    BinaryPolynomial A H := by
  induction t with
  | param p => exact .param p
  | hole => exact .var PUnit.unit
  | fork f cs ih =>
    cases f with
    | none => exact BinaryPolynomial.fork ((ih 0).rename (Sigma.mk 0)) ((ih 1).rename (Sigma.mk 1))
    | some x => exact .param (a.op (some x) (fun i => Fin.elim0 i))

theorem LinearPolynomial.binaryPolynomial_value {A N H : Type}
    (a : Algebra (semigroupSignature N) A) (t : LinearPolynomial (semigroupSignature N) A H)
    (v : H → A) : (t.toBinaryPolynomial a).value (binaryEval a) v = t.value a v := by
  induction t with
  | param => rfl
  | hole => rfl
  | fork f cs ih =>
    cases f with
    | some x =>
      change a.op (some x) _ = a.op (some x) _
      congr 1
      funext i
      exact Fin.elim0 i
    | none =>
      change binaryEval a (((cs 0).toBinaryPolynomial a).rename (Sigma.mk 0) |>.value (binaryEval a) v)
        (((cs 1).toBinaryPolynomial a).rename (Sigma.mk 1) |>.value (binaryEval a) v) = _
      simp only [BinaryPolynomial.value_rename,ih]
      exact binaryEval_of_vector a (fun i => (cs i).value a (fun k => v ⟨i,k⟩))

theorem OrdinaryCentral.linear_transfer {A N : Type} {a : Algebra (semigroupSignature N) A}
    {below above : A → A → Prop} (h : OrdinaryCentral (binaryEval a) below above)
    {H : Type} [DecidableEq H] (t : LinearPolynomial (semigroupSignature N) A H)
    (U : Finset H) (v v' w w' : H → A)
    (hv : ∀ i, above (v i) (v' i)) (hw : ∀ i, above (w i) (w' i)) :
    below (t.value a (fun i => if i∈U then w i else v i))
      (t.value a (fun i => if i∈U then w' i else v i)) →
    below (t.value a (fun i => if i∈U then w i else v' i))
      (t.value a (fun i => if i∈U then w' i else v' i)) := by
  simpa only [LinearPolynomial.binaryPolynomial_value] using
    h H (t.toBinaryPolynomial a) U v v' w w' hv hw

theorem OrdinaryCentral.linearAbelian {A N : Type} {a : Algebra (semigroupSignature N) A}
    (e : ObserverCongruence a) (h : OrdinaryCentral (binaryEval a) Eq e.eqv.r) :
    e.LinearAbelian := by
  intro H _ _ c U base v v' w w' hv hv' hw hw'
  exact h.linear_transfer c U v v' w w'
    (fun i => e.eqv.trans (e.eqv.symm (hv i)) (hv' i))
    (fun i => e.eqv.trans (e.eqv.symm (hw i)) (hw' i))

theorem OrdinaryCentral.quotient_total_linearAbelian {A N : Type}
    {a : Algebra (semigroupSignature N) A} (e : ObserverCongruence a)
    (h : OrdinaryCentral (binaryEval a) e.eqv.r (fun _ _ => True)) :
    (ObserverCongruence.total e.quotAlg).LinearAbelian := by
  classical
  intro H _ _ c U base v v' w w' _ _ _ _ he
  let c' := c.mapParams (fun q => q.out)
  have hmap (t : H → Quotient e.eqv) :
      e.toQuot (c'.value a (fun i => (t i).out)) = c.value e.quotAlg t := by
    rw [← LinearPolynomial.value_mapParams_quot]
    have ht : (fun i => e.toQuot (t i).out)=t := funext fun i => Quotient.out_eq (t i)
    rw [ht]
    rw [show c'.mapParams e.toQuot = c from
      LinearPolynomial.mapParams_of_section e.toQuot (fun q => q.out) (fun q => Quotient.out_eq q) c]
  have hval (u t : H → Quotient e.eqv) :
      e.toQuot (c'.value a (fun i => if i∈U then (t i).out else (u i).out)) =
      c.value e.quotAlg (fun i => if i∈U then t i else u i) := by
    rw [← hmap]
    congr 2
    funext i
    by_cases hi : i∈U <;> simp [hi]
  rw [← hval v w, ← hval v w'] at he
  rw [← hval v' w, ← hval v' w']
  exact e.toQuot_eq.mpr (h.linear_transfer c' U
    (fun i => (v i).out) (fun i => (v' i).out) (fun i => (w i).out) (fun i => (w' i).out)
    (fun _ => trivial) (fun _ => trivial) (e.toQuot_eq.mp he))

namespace ThreeLower

theorem ordinaryChain_no_conjunction (m : A → A → A) (h : OrdinarySimpleChain m) :
    ¬ HasConjunctiveContext (namedBinaryObserver m) := by
  let a := namedBinaryObserver m
  have hcard (X : Type) (f : X → A) (hf : Function.Injective f) :
      Nat.card X ≤ 3 := by
    simpa only [Nat.card_eq_fintype_card (α := A),Fintype.card_fin] using
      Finite.card_le_of_injective f hf
  have hseq : ∃ n, SequentialTower (semigroupSignature A) 3 A a n := by
    rcases h with h | ⟨e,ht,hu⟩
    · let e := ObserverCongruence.total a
      have hl : e.LinearAbelian := h.linearAbelian e
      refine ⟨1,.layer e hl.sequential (fun p => hcard (Subtype _) Subtype.val Subtype.val_injective) (.top ⟨?_⟩)⟩
      intro x y
      obtain ⟨x,rfl⟩ := e.toQuot_surjective x
      obtain ⟨y,rfl⟩ := e.toQuot_surjective y
      exact e.toQuot_eq.mpr trivial
    · letI : Finite (Quotient e.eqv) := Finite.of_surjective e.toQuot e.toQuot_surjective
      let d := ObserverCongruence.total e.quotAlg
      have hl : d.LinearAbelian := hu.quotient_total_linearAbelian e
      have he : Nat.card (Quotient e.eqv) ≤ 3 := by
        simpa only [Nat.card_eq_fintype_card (α := A),Fintype.card_fin] using
          Finite.card_le_of_surjective e.toQuot e.toQuot_surjective
      refine ⟨2,.layer e (ht.linearAbelian e).sequential
        (fun p => hcard (Subtype _) Subtype.val Subtype.val_injective)
        (.layer d hl.sequential (fun p => ?_) (.top ⟨?_⟩))⟩
      · exact (Finite.card_le_of_injective (fun (x : {q : Quotient e.eqv // d.eqv.r p q}) => x.val)
          (fun _ _ h => Subtype.ext h)).trans he
      · intro x y
        obtain ⟨x,rfl⟩ := d.toQuot_surjective x
        obtain ⟨y,rfl⟩ := d.toQuot_surjective y
        exact d.toQuot_eq.mpr trivial
  obtain ⟨n,t⟩ := hseq
  exact (t.polynomialTyped 2 (by decide) semigroupSignature_arity_le).no_conjunctiveContext
    2 semigroupSignature_arity_le

theorem three_ordinary_dichotomy (m : A → A → A) :
    OrdinarySimpleChain m ↔ PolynomialTyped (namedBinaryObserver m) := by
  constructor
  · intro h
    exact (three_table_dichotomy m).2.1.mpr (ordinaryChain_no_conjunction m h)
  · intro h
    obtain ⟨i,hi⟩ := table_enumerates m
    have hen : table i.val=m := hi
    rcases catalogs_cover i.val i.isLt with hl | hr
    · have hc := catalogCodes_sound lowerCatalog _ hl
      rw [hen] at hc
      exact False.elim ((three_table_dichotomy m).2.1.mp h hc)
    · exact hen ▸ centralCatalog_ordinary i.val hr

end ThreeLower
end P10
