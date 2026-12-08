import P10.SequentialTower

namespace P10

structure ObserverEmbedding {S : Signature.{0}} {A B : Type}
    (a : Algebra S A) (b : Algebra S B) where
  fn : A → B
  inj : Function.Injective fn
  map_op : ∀ f v, fn (a.op f v) = b.op f (fun i => fn (v i))

def ObserverCongruence.pullback {S : Signature.{0}} {A B : Type} {a : Algebra S A}
    {b : Algebra S B} (e : ObserverCongruence b) (E : ObserverEmbedding a b) :
    ObserverCongruence a where
  eqv := ⟨fun x y => e.eqv.r (E.fn x) (E.fn y),
    ⟨fun _ => e.eqv.refl _, fun h => e.eqv.symm h, fun h h' => e.eqv.trans h h'⟩⟩
  compatible := fun f v w h => by
    change e.eqv.r (E.fn (a.op f v)) (E.fn (a.op f w))
    rw [E.map_op,E.map_op]
    exact e.compatible f _ _ h

def ObserverEmbedding.toQuotient {S : Signature.{0}} {A B : Type} {a : Algebra S A}
    {b : Algebra S B} (E : ObserverEmbedding a b) (e : ObserverCongruence b)
    (hinj : ∀ x y, (e.pullback E).eqv.r x y → x=y) : ObserverEmbedding a e.quotAlg where
  fn := fun x => e.toQuot (E.fn x)
  inj := fun x y h => hinj x y (e.toQuot_eq.mp h)
  map_op := fun f v => by rw [E.map_op, e.op_toQuot]

def LinearPolynomial.mapParams {S : Signature.{0}} {A B H : Type}
    (φ : A → B) : LinearPolynomial S A H → LinearPolynomial S B H
  | .param p => .param (φ p)
  | .hole => .hole
  | .fork f cs => .fork f (fun i => (cs i).mapParams φ)

theorem LinearPolynomial.value_mapParams {S : Signature.{0}} {A B H : Type}
    {a : Algebra S A} {b : Algebra S B} (E : ObserverEmbedding a b)
    (c : LinearPolynomial S A H) (v : H → A) :
    (c.mapParams E.fn).value b (fun i => E.fn (v i)) = E.fn (c.value a v) := by
  induction c with
  | param p => rfl
  | hole => rfl
  | fork f cs ih =>
    simp only [mapParams,value,E.map_op,ih]

theorem ObserverCongruence.SequentialAbelian.pullback {S : Signature.{0}} {A B : Type}
    {a : Algebra S A} {b : Algebra S B} {e : ObserverCongruence b}
    (h : e.SequentialAbelian) (E : ObserverEmbedding a b) : (e.pullback E).SequentialAbelian := by
  intro H fh c base
  obtain ⟨ord,hord⟩ := h H (c.mapParams E.fn) (fun i => E.fn (base i))
  refine ⟨ord,fun l u v w z hl hu hv hw hz he => ?_⟩
  have hleft : (fun i => if (ord i).val < l then E.fn (v i) else E.fn (z i)) =
      (fun i => E.fn (if (ord i).val < l then v i else z i)) := by
    funext i
    split <;> simp_all
  have hright : (fun i => if (ord i).val < l then E.fn (v i) else
      if (ord i).val < u then E.fn (w i) else E.fn (z i)) =
      (fun i => E.fn (if (ord i).val < l then v i else if (ord i).val < u then w i else z i)) := by
    funext i
    by_cases h : (ord i).val < l <;> by_cases h' : (ord i).val < u <;> simp [h,h']
  have hreset : (fun i => if l ≤ (ord i).val ∧ (ord i).val < u then E.fn (w i) else E.fn (z i)) =
      (fun i => E.fn (if l ≤ (ord i).val ∧ (ord i).val < u then w i else z i)) := by
    funext i
    split <;> simp_all
  have ho := hord l u _ _ _ hl hu hv hw hz
  rw [hleft,hright,hreset] at ho
  simp only [LinearPolynomial.value_mapParams] at ho
  exact E.inj (ho (congrArg E.fn he))

theorem ObserverCongruence.seqAbelian_of_same_relation {S : Signature.{0}} {A : Type}
    {a : Algebra S A} {e e' : ObserverCongruence a}
    (he : ∀ x y, e.eqv.r x y ↔ e'.eqv.r x y) (hs : e.SequentialAbelian) :
    e'.SequentialAbelian := by
  intro H hh c base
  obtain ⟨ord,hord⟩ := hs H c base
  exact ⟨ord,fun l u v w z hl hu hv hw hz => hord l u v w z hl hu
    (fun i => (he _ _).mpr (hv i)) (fun i => (he _ _).mpr (hw i)) (fun i => (he _ _).mpr (hz i))⟩

theorem SequentialTower.excludes_embedding {S : Signature.{0}} {A B : Type}
    {a : Algebra S A} {b : Algebra S B} (s j : Nat) (tower : SequentialTower S s B b j)
    (hn : ∃ x y : A, x ≠ y)
    (h : ∀ e : ObserverCongruence a, e.SequentialAbelian → ∀ x y, e.eqv.r x y → x=y) :
    ¬ Nonempty (ObserverEmbedding a b) := by
  induction tower with
  | top hsub =>
    rintro ⟨E⟩
    obtain ⟨x,y,hxy⟩ := hn
    exact hxy (E.inj (hsub.allEq _ _))
  | layer e he _ _ ih =>
    rintro ⟨E⟩
    exact ih ⟨E.toQuotient e (h _ (he.pullback E))⟩

end P10
