import P10.BinarySwitchBridge
import Mathlib.Data.Fintype.Powerset

namespace P10

def namedBinaryObserver {A : Type} (m : A → A → A) :
    Algebra (semigroupSignature A) A :=
  ⟨fun f => match f with
    | none => fun v => m (v (0 : Fin 2)) (v (1 : Fin 2))
    | some c => fun _ => c⟩

theorem namedBinaryObserver_nonleaf {A : Type} (m : A → A → A) (p : A) :
    NonleafValues (namedBinaryObserver m) p ↔ ∃ x y, m x y=p := by
  constructor
  · rintro ⟨⟨f,v⟩,hn,he⟩
    cases f with
    | none => exact ⟨(v 0).eval (namedBinaryObserver m),(v 1).eval (namedBinaryObserver m),he⟩
    | some x =>
      rw [Term.nodes_node] at hn
      have hh : (∑ i : Fin 0, (v i).nodes) = 0 := by simp
      change 2 ≤ 1 + ∑ i : Fin 0, (v i).nodes at hn
      omega
  · rintro ⟨x,y,rfl⟩
    let tx : Term (semigroupSignature A) := .node (some x) (fun i => Fin.elim0 i)
    let ty : Term (semigroupSignature A) := .node (some y) (fun i => Fin.elim0 i)
    let t : Term (semigroupSignature A) := .node none (![tx,ty] : Fin 2 → Term (semigroupSignature A))
    refine ⟨t,?_,rfl⟩
    rw [show t.nodes=1+tx.nodes+ty.nodes by
      simp only [t,Term.nodes_node,Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega]
    have := tx.nodes_pos
    have := ty.nodes_pos
    omega

abbrev cyclicThreeObserver := namedBinaryObserver (A := Fin 3) (· + ·)

def cyclicThreeCertificate :
    BinarySwitch.CappedCertificate (binaryEval cyclicThreeObserver)
      (fun _ _ => True) 3 where
  bound := fun _ L => L.card
  leaf := by intro _ _ _ _; simp
  step := by
    change ∀ x y L R, (L=∅ ∨ 0<L.card) → (R=∅ ∨ 0<R.card) →
      x+y ∉ BinarySwitch.combine (· + ·) x y L R →
      min 3 (L.card+R.card) ≤ (BinarySwitch.combine (· + ·) x y L R).card
    decide
  below := by decide

theorem cyclicThree_checker_proves_cancellation : CancellationBound cyclicThreeObserver 3 :=
  cyclicThreeCertificate.cancellationBound cyclicThreeObserver _ _ (fun _ _ _ _ => trivial)

end P10
