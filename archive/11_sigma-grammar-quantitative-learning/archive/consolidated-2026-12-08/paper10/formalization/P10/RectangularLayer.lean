import P10.AbsorbingLayer

namespace P10

abbrev binaryEval {N B : Type} (a : Algebra (semigroupSignature N) B) (x y : B) :=
  a.op none ![x,y]

structure RectangularChart {N B : Type} (a : Algebra (semigroupSignature N) B)
    (I J : Type) where
  element : I × J → B
  injective : Function.Injective element
  left : ∀ s, ∃ F : I → I, ∀ i j, binaryEval a s (element (i,j)) = element (F i,j)
  right : ∀ s, ∃ F : J → J, ∀ i j, binaryEval a (element (i,j)) s = element (i,F j)
  product : ∀ i j i' j', binaryEval a (element (i,j)) (element (i',j')) = element (i,j')

section
variable {N B I J : Type} {a : Algebra (semigroupSignature N) B}
    (C : RectangularChart a I J)

def RectangularChart.congruence : ObserverCongruence a :=
  binaryObserverCongruence a (collapseSetoid (Set.range C.element))
    (fun s _ _ h => by
      rcases h with rfl | ⟨⟨⟨i,j⟩,rfl⟩,⟨⟨i',j'⟩,rfl⟩⟩
      · exact Or.inl rfl
      · obtain ⟨F,hF⟩ := C.left s
        exact Or.inr ⟨⟨(F i,j),(hF i j).symm⟩,⟨(F i',j'),(hF i' j').symm⟩⟩)
    (fun s _ _ h => by
      rcases h with rfl | ⟨⟨⟨i,j⟩,rfl⟩,⟨⟨i',j'⟩,rfl⟩⟩
      · exact Or.inl rfl
      · obtain ⟨F,hF⟩ := C.right s
        exact Or.inr ⟨⟨(i,F j),(hF i j).symm⟩,⟨(i',F j'),(hF i' j').symm⟩⟩)

noncomputable def RectangularChart.coordinates [Nonempty I] [Nonempty J] (x : B) : I × J := by
  classical
  exact if h : x ∈ Set.range C.element then h.choose else Classical.arbitrary _

theorem RectangularChart.element_coordinates [Nonempty I] [Nonempty J] (x : B)
    (h : x ∈ Set.range C.element) : C.element (C.coordinates x) = x := by
  classical
  simpa [coordinates,h] using h.choose_spec

inductive OneRead (H B X : Type) : Type
  | constant (x : X)
  | read (i : H) (f : B → X)

def OneRead.eval {H B X : Type} (r : OneRead H B X) (v : H → B) : X := match r with
  | .constant x => x
  | .read i f => f (v i)

def OneRead.relabel {H K B X : Type} (f : H → K) (r : OneRead H B X) : OneRead K B X :=
  match r with
  | .constant x => .constant x
  | .read i g => .read (f i) g

def OneRead.map {H B X Y : Type} (f : X → Y) (r : OneRead H B X) : OneRead H B Y :=
  match r with
  | .constant x => .constant (f x)
  | .read i g => .read i (fun b => f (g b))

@[simp] theorem OneRead.eval_relabel {H K B X : Type} (f : H → K) (r : OneRead H B X)
    (v : K → B) : (r.relabel f).eval v = r.eval (fun i => v (f i)) := by cases r <;> rfl

@[simp] theorem OneRead.eval_map {H B X Y : Type} (f : X → Y) (r : OneRead H B X)
    (v : H → B) : (r.map f).eval v = f (r.eval v) := by cases r <;> rfl

theorem OneRead.transfer {H B X : Type} [DecidableEq H] (r : OneRead H B X)
    (U : Finset H) (v v' w w' : H → B)
    (h : r.eval (fun i => if i∈U then w i else v i) =
      r.eval (fun i => if i∈U then w' i else v i)) :
    r.eval (fun i => if i∈U then w i else v' i) =
      r.eval (fun i => if i∈U then w' i else v' i) := by
  cases r with
  | constant => rfl
  | read i f =>
    by_cases hi : i ∈ U
    · simpa only [OneRead.eval,if_pos hi] using h
    · simp only [OneRead.eval,if_neg hi]

theorem RectangularChart.polynomial_value [Nonempty I] [Nonempty J]
    {H : Type} (c : LinearPolynomial (semigroupSignature N) B H) (b : H → B) :
    (∃ s, ∀ v, (∀ i, C.congruence.eqv.r (b i) (v i)) → c.value a v = s) ∨
    (∃ (r : OneRead H B I) (t : OneRead H B J),
      ∀ v, (∀ i, C.congruence.eqv.r (b i) (v i)) →
        c.value a v = C.element (r.eval v,t.eval v)) := by
  classical
  induction c with
  | param s => exact Or.inl ⟨s,fun _ _ => rfl⟩
  | hole =>
    by_cases hb : b PUnit.unit ∈ Set.range C.element
    · refine Or.inr ⟨.read PUnit.unit (fun x => (C.coordinates x).1),
        .read PUnit.unit (fun x => (C.coordinates x).2),fun v hv => ?_⟩
      have hm : v PUnit.unit ∈ Set.range C.element := by
        rcases hv PUnit.unit with he | he
        · exact he ▸ hb
        · exact he.2
      exact (C.element_coordinates _ hm).symm
    · refine Or.inl ⟨b PUnit.unit,fun v hv => ?_⟩
      rcases hv PUnit.unit with he | he
      · exact he.symm
      · exact False.elim (hb he.1)
  | @fork f H cs ih =>
    cases f with
    | some x =>
      refine Or.inl ⟨a.op (some x) (fun i => Fin.elim0 i),?_⟩
      intro v _
      change a.op (some x) _ = _
      congr 1
      funext i
      exact Fin.elim0 i
    | none =>
      let e (j : Fin 2) (v : Sigma H → B) := (cs j).value a (fun k => v ⟨j,k⟩)
      have hvec (v : Fin 2 → B) : v = ![v 0,v 1] := by
        funext i
        have hi : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
        rcases hi i with rfl | rfl <;> rfl
      have hroot (v : Sigma H → B) :
          (LinearPolynomial.fork none cs).value a v = binaryEval a (e 0 v) (e 1 v) :=
        congrArg (a.op none) (hvec (fun j => e j v))
      have hchild (j : Fin 2) :
          (∃ s, ∀ v, (∀ i, C.congruence.eqv.r (b i) (v i)) → e j v = s) ∨
          (∃ (r : OneRead (Sigma H) B I) (t : OneRead (Sigma H) B J),
            ∀ v, (∀ i, C.congruence.eqv.r (b i) (v i)) →
              e j v = C.element (r.eval v,t.eval v)) := by
        rcases ih j (fun k => b ⟨j,k⟩) with ⟨s,hs⟩ | ⟨r,t,he⟩
        · exact Or.inl ⟨s,fun v hv => hs _ (fun k => hv ⟨j,k⟩)⟩
        · exact Or.inr ⟨r.relabel (Sigma.mk j),t.relabel (Sigma.mk j),fun v hv => by
            simpa using he _ (fun k => hv ⟨j,k⟩)⟩
      rcases hchild 0 with ⟨x,hx⟩ | ⟨rx,tx,hx⟩ <;>
        rcases hchild 1 with ⟨y,hy⟩ | ⟨ry,ty,hy⟩
      · exact Or.inl ⟨binaryEval a x y,fun v hv => by rw [hroot,hx v hv,hy v hv]⟩
      · obtain ⟨F,hF⟩ := C.left x
        refine Or.inr ⟨ry.map F,ty,fun v hv => ?_⟩
        rw [hroot,hx v hv,hy v hv,hF,OneRead.eval_map]
      · obtain ⟨F,hF⟩ := C.right y
        refine Or.inr ⟨rx,tx.map F,fun v hv => ?_⟩
        rw [hroot,hx v hv,hy v hv,hF,OneRead.eval_map]
      · exact Or.inr ⟨rx,ty,fun v hv => by rw [hroot,hx v hv,hy v hv,C.product]⟩

theorem RectangularChart.linearAbelian [Nonempty I] [Nonempty J] :
    C.congruence.LinearAbelian := by
  intro H fH dH c U b v v' w w' hv hv' hw hw' he
  have mix (u t : H → B) (hu : ∀ i, C.congruence.eqv.r (b i) (u i))
      (ht : ∀ i, C.congruence.eqv.r (b i) (t i)) (i : H) :
      C.congruence.eqv.r (b i) (if i∈U then t i else u i) := by
    by_cases hi : i∈U
    · simpa only [if_pos hi] using ht i
    · simpa only [if_neg hi] using hu i
  rcases C.polynomial_value c b with ⟨s,hs⟩ | ⟨r,t,ht⟩
  · rw [hs _ (mix v' w hv' hw),hs _ (mix v' w' hv' hw')]
  · rw [ht _ (mix v w hv hw),ht _ (mix v w' hv hw')] at he
    rw [ht _ (mix v' w hv' hw),ht _ (mix v' w' hv' hw')]
    have h := C.injective he
    exact congrArg C.element (Prod.ext (r.transfer U v v' w w' (congrArg Prod.fst h))
      (t.transfer U v v' w w' (congrArg Prod.snd h)))

end
end P10
