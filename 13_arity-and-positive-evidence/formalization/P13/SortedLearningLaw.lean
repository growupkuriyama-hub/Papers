import P13.InternalClasses

/-! The operational part of the test in §7 uses only contexts,
their closure under varying one child, and type compatibility.
No tuple-cut enumeration is assumed in this module. -/
namespace P13.SortedLearning

universe u v w x
variable {I : Type u} {O : I→Type v}

/-- A typed signature whose observation contexts take values at
one distinguished example sort. -/
structure Signature (O : I→Type v) where
  root : I
  Ty : I→Type w
  ty : ∀ {i}, O i→Ty i
  Ctx : I→Type x
  fill : ∀ {i}, Ctx i→O i→O root
  identity : Ctx root
  identity_fill : ∀ a, fill identity a=a
  Op : ∀ (r : ℕ), (Fin r→I)→I→Type x
  apply : ∀ {r src dst}, Op r src dst → ((j : Fin r)→O (src j)) → O dst
  apply_type : ∀ {r src dst} (p : Op r src dst) {a b}, (∀ j, ty (a j)=ty (b j)) →
    ty (apply p a)=ty (apply p b)
  vary : ∀ {r src dst} (_ : Op r src dst) (_ : Ctx dst) (_ : (j : Fin r)→O (src j))
    (k : Fin r), Ctx (src k)
  vary_fill : ∀ {r src dst} (p : Op r src dst) (E : Ctx dst) (args : (j : Fin r)→O (src j))
    (k : Fin r) (t : O (src k)),
    fill (vary p E args k) t = fill E (apply p (Function.update args k t))

namespace Signature
variable (M : Signature O)

def Equiv (L : Set (O M.root)) {i : I} (a b : O i) : Prop :=
  M.ty a=M.ty b ∧ ∀ E : M.Ctx i, M.fill E a∈L ↔ M.fill E b∈L

theorem Equiv.refl (L : Set (O M.root)) {i : I} (a : O i) : M.Equiv L a a :=
  ⟨rfl,fun _ => Iff.rfl⟩

theorem Equiv.symm {L : Set (O M.root)} {i : I} {a b : O i} (h : M.Equiv L a b) :
    M.Equiv L b a :=
  ⟨h.1.symm,fun E => (h.2 E).symm⟩

theorem Equiv.trans {L : Set (O M.root)} {i : I} {a b c : O i}
    (h : M.Equiv L a b) (h' : M.Equiv L b c) : M.Equiv L a c :=
  ⟨h.1.trans h'.1,fun E => (h.2 E).trans (h'.2 E)⟩

def Promise (L : Set (O M.root)) : Prop :=
  ∀ {i} {a b : O i}, M.ty a=M.ty b →
    (∃ E : M.Ctx i, M.fill E a∈L ∧ M.fill E b∈L) → M.Equiv L a b

theorem equiv_update {L : Set (O M.root)} {r : ℕ} {src : Fin r→I} {dst : I}
    (p : M.Op r src dst) (a : (j : Fin r)→O (src j)) (k : Fin r)
    {u v : O (src k)} (h : M.Equiv L u v) :
    M.Equiv L (M.apply p (Function.update a k u)) (M.apply p (Function.update a k v)) := by
  refine ⟨M.apply_type p (fun j => ?_),fun E => ?_⟩
  · by_cases hj : j=k
    · subst j
      simpa only [Function.update_self] using h.1
    · rw [Function.update_of_ne hj,Function.update_of_ne hj]
  · rw [←M.vary_fill p E a k u,←M.vary_fill p E a k v]
    exact h.2 (M.vary p E a k)

theorem equiv_apply {L : Set (O M.root)} {r : ℕ} {src : Fin r→I} {dst : I}
    (p : M.Op r src dst) {a b : (j : Fin r)→O (src j)}
    (h : ∀ j, M.Equiv L (a j) (b j)) :
    M.Equiv L (M.apply p a) (M.apply p b) := by
  let swap (K : Finset (Fin r)) (j : Fin r) := if j∈K then b j else a j
  have hSwap (K : Finset (Fin r)) : M.Equiv L (M.apply p a) (M.apply p (swap K)) := by
    induction K using Finset.induction_on with
    | empty =>
      have he : swap ∅=a := funext (fun j => by simp [swap])
      rw [he]
      exact Equiv.refl M L _
    | @insert k K hk ih =>
      have h₀ : Function.update (swap K) k (a k)=swap K := by
        funext j
        by_cases hj : j=k
        · subst j
          simp [swap,hk]
        · simp only [Function.update_of_ne hj]
      have h₁ : Function.update (swap K) k (b k)=swap (insert k K) := by
        funext j
        by_cases hj : j=k
        · subst j
          simp [swap]
        · simp [swap,hj,Function.update_of_ne]
      have hStep := equiv_update M p (swap K) k (h k)
      rw [h₀,h₁] at hStep
      exact Equiv.trans M ih hStep
  have hAll : swap Finset.univ=b := funext (fun j => by simp [swap])
  rw [←hAll]
  exact hSwap Finset.univ

def DataOK (c : O M.root→O M.root) (L : Set (O M.root)) : Prop :=
  ∀ w, c w∈L ↔ w∈L

def Test (c : O M.root→O M.root) (K : Set (O M.root)) {i : I} (a b : O i) : Prop :=
  M.ty a=M.ty b ∧ ∃ E : M.Ctx i, c (M.fill E a)∈K ∧ c (M.fill E b)∈K

theorem Test.mono {c : O M.root→O M.root} {K K' : Set (O M.root)} (h : K⊆K')
    {i : I} {a b : O i} (p : M.Test c K a b) : M.Test c K' a b := by
  obtain ⟨ht,E,ha,hb⟩ := p
  exact ⟨ht,E,h ha,h hb⟩

theorem Test.sound {c : O M.root→O M.root} {K L : Set (O M.root)} (hK : K⊆L)
    (hC : M.DataOK c L) (hL : M.Promise L) {i : I} {a b : O i}
    (p : M.Test c K a b) : M.Equiv L a b := by
  obtain ⟨ht,E,ha,hb⟩ := p
  exact hL ht ⟨E,(hC _).mp (hK ha),(hC _).mp (hK hb)⟩

end Signature
end P13.SortedLearning
