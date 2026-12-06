import P10.ReesRelations

namespace P10
section
variable {N B : Type}

/-- On a signature with one binary symbol and named constants, stability
of a relation under the two basic translations suffices for congruence. -/
def binaryObserverCongruence (a : Algebra (semigroupSignature N) B) (E : Setoid B)
    (hl : ∀ s x y, E.r x y → E.r (a.op none ![s,x]) (a.op none ![s,y]))
    (hr : ∀ s x y, E.r x y → E.r (a.op none ![x,s]) (a.op none ![y,s])) :
    ObserverCongruence a where
  eqv := E
  compatible := by
    intro f v w h
    cases f with
    | some x =>
      have he : v = w := funext fun i => Fin.elim0 i
      rw [he]
    | none =>
      change (Fin 2 → B) at v w
      have vec (z : Fin 2 → B) : ![z 0,z 1] = z := by
        funext i
        have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        rcases hi i with rfl | rfl <;> rfl
      rw [← vec v, ← vec w]
      exact E.trans (hr (v 1) (v 0) (w 0) (h 0))
        (hl (w 0) (v 1) (w 1) (h 1))

def collapseSetoid (C : Set B) : Setoid B where
  r := fun x y => x = y ∨ x ∈ C ∧ y ∈ C
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · intro x y h
      rcases h with rfl | ⟨hx,hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hy,hx⟩
    · intro x y z h h'
      rcases h with rfl | ⟨hx,hy⟩
      · exact h'
      rcases h' with rfl | ⟨_,hz⟩
      · exact Or.inr ⟨hx,hy⟩
      · exact Or.inr ⟨hx,hz⟩

variable (a : Algebra (semigroupSignature N) B) (C : Set B) (z : B)
    (hL : ∀ x y, x ∈ C → a.op none ![x,y] = z)
    (hR : ∀ x y, y ∈ C → a.op none ![x,y] = z)

def absorbingCollapse : ObserverCongruence a :=
  binaryObserverCongruence a (collapseSetoid C)
    (fun s _ _ h => by
      rcases h with rfl | ⟨hx,hy⟩
      · exact Or.inl rfl
      · exact Or.inl ((hR s _ hx).trans (hR s _ hy).symm))
    (fun s _ _ h => by
      rcases h with rfl | ⟨hx,hy⟩
      · exact Or.inl rfl
      · exact Or.inl ((hL _ s hx).trans (hL _ s hy).symm))

theorem collapse_class_fixed {H : Type} (C : Set B) (base : H → B) (i : H)
    (v : H → B) (hv : ∀ i, (collapseSetoid C).r (base i) (v i)) :
    v i = base i ∨ v i ∈ C := by
  rcases hv i with he | he
  · exact Or.inl he.symm
  · exact Or.inr he.2

include hL hR in
theorem absorbingPolynomial {H : Type} (c : LinearPolynomial (semigroupSignature N) B H)
    (b : H → B) :
    (∃ k, ∀ v, (∀ i, (collapseSetoid C).r (b i) (v i)) → c.value a v = k) ∨
    (∃ j, ∀ v, (∀ i, (collapseSetoid C).r (b i) (v i)) → c.value a v = v j) := by
  classical
  induction c with
  | param k => exact Or.inl ⟨k,fun _ _ => rfl⟩
  | hole => exact Or.inr ⟨PUnit.unit, fun _ _ => rfl⟩
  | @fork f H cs ih =>
    cases f with
    | some x =>
      refine Or.inl ⟨a.op (some x) (fun i => Fin.elim0 i), ?_⟩
      intro v _
      change a.op (some x) _ = _
      congr 1
      funext i
      exact Fin.elim0 i
    | none =>
      have ch (j : Fin 2) :
          (∃ k, ∀ v : Sigma H → B, (∀ i, (collapseSetoid C).r (b i) (v i)) →
            (cs j).value a (fun t => v ⟨j,t⟩) = k) ∨
          (∀ v : Sigma H → B, (∀ i, (collapseSetoid C).r (b i) (v i)) →
            (cs j).value a (fun t => v ⟨j,t⟩) ∈ C) := by
        rcases ih j (fun t => b ⟨j,t⟩) with ⟨k,hk⟩ | ⟨t,ht⟩
        · exact Or.inl ⟨k, fun v hv => hk _ (fun t => hv ⟨j,t⟩)⟩
        · by_cases hb : b ⟨j,t⟩ ∈ C
          · refine Or.inr (fun v hv => ?_)
            rw [ht _ (fun t => hv ⟨j,t⟩)]
            rcases hv ⟨j,t⟩ with he | he
            · exact he ▸ hb
            · exact he.2
          · refine Or.inl ⟨b ⟨j,t⟩, fun v hv => ?_⟩
            rw [ht _ (fun t => hv ⟨j,t⟩)]
            rcases hv ⟨j,t⟩ with he | he
            · exact he.symm
            · exact False.elim (hb he.1)
      have hvec (v : Fin 2 → B) : v = ![v 0,v 1] := by
        funext i
        have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        rcases hi i with rfl | rfl <;> rfl
      let val (j : Fin 2) (v : Sigma H → B) := (cs j).value a (fun t => v ⟨j,t⟩)
      have he (v : Sigma H → B) :
          (LinearPolynomial.fork none cs).value a v =
            a.op none ![val 0 v,val 1 v] := by
        exact congrArg (a.op none) (hvec (fun j => val j v))
      left
      rcases ch 0 with ⟨k,hk⟩ | hk
      · rcases ch 1 with ⟨l,hl⟩ | hl
        · exact ⟨a.op none ![k,l],fun v hv => by rw [he]; simp only [val,hk v hv,hl v hv]⟩
        · exact ⟨z,fun v hv => (he v).trans (hR _ _ (hl v hv))⟩
      · exact ⟨z,fun v hv => (he v).trans (hL _ _ (hk v hv))⟩

theorem absorbingCollapse_linearAbelian :
    (absorbingCollapse a C z hL hR).LinearAbelian := by
  intro H fH dH c U base v v' w w' hv hv' hw hw' he
  have mix (u t : H → B) (hu : ∀ i, (collapseSetoid C).r (base i) (u i))
      (ht : ∀ i, (collapseSetoid C).r (base i) (t i)) (i : H) :
      (collapseSetoid C).r (base i) (if i ∈ U then t i else u i) := by
    by_cases hi : i ∈ U
    · simpa only [if_pos hi] using ht i
    · simpa only [if_neg hi] using hu i
  rcases absorbingPolynomial a C z hL hR c base with ⟨k,hk⟩ | ⟨j,hj⟩
  · rw [hk _ (mix v' w hv' hw),hk _ (mix v' w' hv' hw')]
  · rw [hj _ (mix v w hv hw),hj _ (mix v w' hv hw')] at he
    rw [hj _ (mix v' w hv' hw),hj _ (mix v' w' hv' hw')]
    by_cases hj' : j ∈ U
    · simpa only [if_pos hj'] using he
    · simp only [if_neg hj']

end
end P10
