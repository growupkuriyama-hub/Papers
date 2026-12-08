import P10.QuotientEmbedding
import P10.ReesAdjacent

namespace P10

def ObserverEmbedding.quotientPullback {S : Signature.{0}} {A B : Type}
    {a : Algebra S A} {b : Algebra S B} (E : ObserverEmbedding a b) (e : ObserverCongruence b) :
    ObserverEmbedding (e.pullback E).quotAlg e.quotAlg where
  fn := Quotient.lift (fun x => e.toQuot (E.fn x)) (fun _ _ h => e.toQuot_eq.mpr h)
  inj := by
    intro x y h
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        exact Quotient.sound (e.toQuot_eq.mp h)
  map_op := by
    intro f v
    classical
    let d := e.pullback E
    choose x hx using fun i => d.toQuot_surjective (v i)
    rw [show v = fun i => d.toQuot (x i) from funext fun i => (hx i).symm,d.op_toQuot]
    change e.toQuot (E.fn (a.op f x)) = e.quotAlg.op f (fun i => e.toQuot (E.fn (x i)))
    rw [E.map_op,e.op_toQuot]

theorem SequentialTower.pullback {S : Signature.{0}} {B : Type}
    {b : Algebra S B} {s n : Nat} (T : SequentialTower S s B b n) :
    ∀ [Finite B] {A : Type} {a : Algebra S A}, ObserverEmbedding a b →
      SequentialTower S s A a n := by
  induction T with
  | top h =>
    intro _ A a E
    exact .top ⟨fun x y => E.inj (h.allEq _ _)⟩
  | layer e he hs _ ih =>
    intro _ A a E
    let d := e.pullback E
    letI : Finite (Quotient e.eqv) := Finite.of_surjective e.toQuot e.toQuot_surjective
    have hcard (p : A) : Nat.card {q : A // d.eqv.r p q} ≤ s := by
      let f (q : {q : A // d.eqv.r p q}) : {q : _ // e.eqv.r (E.fn p) q} := ⟨E.fn q.val,q.property⟩
      have hi : Function.Injective f := fun x y hh =>
        Subtype.ext (E.inj (congrArg (fun (z : {q : _ // e.eqv.r (E.fn p) q}) => z.val) hh))
      exact (Finite.card_le_of_injective f hi).trans (hs (E.fn p))
    exact .layer d (he.pullback E) hcard (ih (E.quotientPullback e))

noncomputable def quotientFactorEmbedding {S : Signature.{0}} {A : Type} {a : Algebra S A}
    (e e' : ObserverCongruence a) (d : ObserverCongruence e.quotAlg)
    (hf : ∀ x y, d.eqv.r (e.toQuot x) (e.toQuot y) ↔ e'.eqv.r x y) :
    ObserverEmbedding d.quotAlg e'.quotAlg := by
  classical
  let f₁ : Quotient e.eqv → Quotient e'.eqv :=
    Quotient.lift e'.toQuot (fun x y he => e'.toQuot_eq.mpr ((hf x y).mp (by
      rw [e.toQuot_eq.mpr he])))
  have f₁mk (x : A) : f₁ (e.toQuot x) = e'.toQuot x := rfl
  let f : Quotient d.eqv → Quotient e'.eqv :=
    Quotient.lift f₁ (fun x y h => by
      obtain ⟨x,rfl⟩ := e.toQuot_surjective x
      obtain ⟨y,rfl⟩ := e.toQuot_surjective y
      rw [f₁mk,f₁mk]
      exact e'.toQuot_eq.mpr ((hf _ _).mp h))
  have fmk (x : A) : f (d.toQuot (e.toQuot x)) = e'.toQuot x := rfl
  have hs : Function.Surjective (fun x => d.toQuot (e.toQuot x)) :=
    d.toQuot_surjective.comp e.toQuot_surjective
  refine ⟨f,?_,?_⟩
  · intro x y he
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := hs y
    rw [fmk,fmk] at he
    exact d.toQuot_eq.mpr ((hf _ _).mpr (e'.toQuot_eq.mp he))
  · intro sym v
    choose x hx using fun i => hs (v i)
    rw [show v = fun i => d.toQuot (e.toQuot (x i)) from funext fun i => (hx i).symm,
      d.op_toQuot,e.op_toQuot,fmk]
    simp only [fmk,e'.op_toQuot]

theorem SequentialTower.factor_step {S : Signature.{0}} {A : Type} [Finite A]
    {a : Algebra S A} (e e' : ObserverCongruence a) (d : ObserverCongruence e.quotAlg)
    (hf : ∀ x y, d.eqv.r (e.toQuot x) (e.toQuot y) ↔ e'.eqv.r x y)
    (hd : d.SequentialAbelian) {n : Nat}
    (t : SequentialTower S (Nat.card A) (Quotient e'.eqv) e'.quotAlg n) :
    SequentialTower S (Nat.card A) (Quotient e.eqv) e.quotAlg (n+1) := by
  letI : Finite (Quotient e'.eqv) := Finite.of_surjective e'.toQuot e'.toQuot_surjective
  letI : Finite (Quotient e.eqv) := Finite.of_surjective e.toQuot e.toQuot_surjective
  refine .layer d hd (fun p => ?_) (t.pullback (quotientFactorEmbedding e e' d hf))
  exact (Finite.card_le_of_injective (fun (q : {q : Quotient e.eqv // d.eqv.r p q}) => q.val)
    (fun _ _ he => Subtype.ext he)).trans (Finite.card_le_of_surjective e.toQuot e.toQuot_surjective)

end P10
