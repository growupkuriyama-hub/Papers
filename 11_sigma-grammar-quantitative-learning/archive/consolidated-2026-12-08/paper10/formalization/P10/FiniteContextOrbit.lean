import P10.FiniteGround

namespace P10

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def basicContextMap (a : Algebra S A) (f : S.Symbol) (j : Fin (S.arity f))
    (v : {i : Fin (S.arity f) // i ≠ j} → A) : A → A :=
  fun x => a.op f (fun i => if hi : i = j then x else v ⟨i,hi⟩)

def basicContextCatalogue (a : Algebra S A) : Finset (A → A) :=
  (Finset.univ : Finset S.Symbol).biUnion fun f =>
    (Finset.univ : Finset (Fin (S.arity f))).biUnion fun j =>
      ((Finset.univ : Finset ({i : Fin (S.arity f) // i ≠ j} → A)).filter
        (fun v => ∀ i, v i ∈ finiteGround a)).image (basicContextMap a f j)

theorem mem_basicContextCatalogue (a : Algebra S A) (m : A → A) :
    m ∈ basicContextCatalogue a ↔
      ∃ f j v, (∀ i, v i ∈ finiteGround a) ∧ basicContextMap a f j v = m := by
  simp [basicContextCatalogue]

def contextOrbitStep (a : Algebra S A) {I : Type} [Fintype I] [DecidableEq I] (s : Finset (I → A)) :
    Finset (I → A) :=
  s ∪ (basicContextCatalogue a).biUnion fun m => s.image (fun y => m ∘ y)

theorem mem_contextOrbitStep (a : Algebra S A) {I : Type} [Fintype I] [DecidableEq I] (s : Finset (I → A))
    (x : I → A) :
    x ∈ contextOrbitStep a s ↔
      x ∈ s ∨ ∃ m ∈ basicContextCatalogue a, ∃ y ∈ s, m ∘ y = x := by
  simp [contextOrbitStep]

def finiteContextOrbit (a : Algebra S A) {I : Type} [Fintype I] [DecidableEq I] (z : I → A) : Finset (I → A) :=
  inflationStage (contextOrbitStep a) {z} (Fintype.card (I → A))

theorem mem_contextOrbit_stage (a : Algebra S A) {I : Type} [Fintype I] [DecidableEq I] (z x : I → A) (k : Nat)
    (hx : x ∈ inflationStage (contextOrbitStep a) {z} k) :
    ∃ c : Context S, ∀ i, c.value a (z i) = x i := by
  induction k generalizing x with
  | zero =>
    have he : x = z := Finset.mem_singleton.mp hx
    exact ⟨.hole,by rw [he]; intro i; rfl⟩
  | succ k ih =>
    rcases (mem_contextOrbitStep _ _ _).mp hx with hs | ⟨m,hm,y,hy,rfl⟩
    · exact ih _ hs
    · obtain ⟨f,j,v,hv,rfl⟩ := (mem_basicContextCatalogue a m).mp hm
      obtain ⟨c,hc⟩ := ih _ hy
      choose t ht using fun i => (mem_finiteGround a (v i)).mp (hv i)
      refine ⟨.step f j (fun i hi => t ⟨i,hi⟩) c,?_⟩
      intro i
      change a.op f (fun k => if hk : k = j then c.value a (z i)
        else (t ⟨k,hk⟩).eval a) = basicContextMap a f j v (y i)
      rw [hc]
      unfold basicContextMap
      congr 1
      funext k
      split
      · rfl
      · exact ht _

theorem mem_finiteContextOrbit (a : Algebra S A) {I : Type} [Fintype I] [DecidableEq I] (z x : I → A) :
    x ∈ finiteContextOrbit a z ↔ ∃ c : Context S, ∀ i, c.value a (z i) = x i := by
  constructor
  · exact mem_contextOrbit_stage a z x _
  · rintro ⟨c,hc⟩
    rw [← show (fun i => c.value a (z i)) = x from funext hc]
    clear x hc
    induction c with
    | hole =>
      change z ∈ finiteContextOrbit a z
      unfold finiteContextOrbit
      generalize Fintype.card (I → A) = k
      induction k with
      | zero => exact Finset.mem_singleton_self _
      | succ k ih => exact Finset.mem_union_left _ ih
    | step f j side c ih =>
      let v : {i : Fin (S.arity f) // i ≠ j} → A := fun i => (side i.val i.property).eval a
      have hm : basicContextMap a f j v ∈ basicContextCatalogue a :=
        (mem_basicContextCatalogue _ _).mpr ⟨f,j,v,fun i => (mem_finiteGround _ _).mpr ⟨_,rfl⟩,rfl⟩
      unfold finiteContextOrbit at *
      have hfix := inflationStage_fixed (contextOrbitStep (I := I) a) {z}
        (fun s => show s ⊆ s ∪ _ from Finset.subset_union_left)
      rw [hfix]
      apply (mem_contextOrbitStep _ _ _).mpr
      exact Or.inr ⟨_,hm,_,ih,rfl⟩

theorem finiteContextOrbit_card (a : Algebra S A) {n : Nat} (z : Fin n → A) :
    (finiteContextOrbit a z).card ≤ (Fintype.card A)^n :=
  (Finset.card_le_card (Finset.subset_univ _)).trans (by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin])

end
end P10
