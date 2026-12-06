import P10.ForkGrowth

namespace P10

variable {S : Signature.{0}} {A : Type} [Fintype A]

def LinearContext.boolValue {H : Type} (c : LinearContext S H) (a : Algebra S A)
    (p p' : H → A) (u : H → Bool) : A :=
  c.value a (fun i => if u i then p' i else p i)

def LinearContext.BoolSensitive {H : Type} (c : LinearContext S H) (a : Algebra S A)
    (p p' : H → A) : Prop :=
  ∀ u, c.boolValue a p p' u = c.value a p → u = fun _ => false

omit [Fintype A] in
theorem LinearContext.boolSensitive_of_full {H : Type} [Fintype H] [DecidableEq H]
    (c : LinearContext S H) (a : Algebra S A) (p p' : H → A)
    (hf : FullySensitive a c p p') : c.BoolSensitive a p p' := by
  intro u he
  funext i
  cases hi : u i
  · rfl
  · let U := Finset.univ.filter fun i => u i = true
    have hU : U.Nonempty := ⟨i,by simp [U,hi]⟩
    have hu : switchAt U p p' = fun i => if u i then p' i else p i := by
      funext i
      simp [switchAt,U]
    exact False.elim (hf U hU (hu ▸ he))

noncomputable def LinearContext.outputSet {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (p p' : H → A) : Finset A :=
  open Classical in Finset.univ.filter fun q => ∃ u, c.boolValue a p p' u = q

@[simp] theorem LinearContext.mem_outputSet {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (p p' : H → A) (q : A) :
    q ∈ c.outputSet a p p' ↔ ∃ u, c.boolValue a p p' u = q := by
  classical
  simp [outputSet]

omit [Fintype A] in
@[simp] theorem LinearContext.boolValue_false {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (p p' : H → A) :
    c.boolValue a p p' (fun _ => false) = c.value a p := by simp [boolValue]

theorem LinearContext.base_mem_outputSet {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (p p' : H → A) :
    c.value a p ∈ c.outputSet a p p' :=
  (c.mem_outputSet _ _ _ _).mpr ⟨_,c.boolValue_false a p p'⟩

theorem LinearContext.outputSet_class {H : Type} (c : LinearContext S H)
    {a : Algebra S A} (e : ObserverCongruence a) (p p' : H → A)
    (he : ∀ i, e.eqv.r (p i) (p' i)) (q : A) (hq : q ∈ c.outputSet a p p') :
    e.eqv.r (c.value a p) q := by
  obtain ⟨u,rfl⟩ := (c.mem_outputSet _ _ _ _).mp hq
  apply c.value_congruent e
  intro i
  cases h : u i
  · simp only [h,Bool.false_eq_true,if_false]
    exact e.eqv.refl _
  · simpa only [h,if_true] using he i

theorem LinearContext.outputSet_class_bound {H : Type} (c : LinearContext S H)
    {a : Algebra S A} (e : ObserverCongruence a) (p p' : H → A)
    (he : ∀ i, e.eqv.r (p i) (p' i)) :
    (c.outputSet a p p').card ≤ Nat.card {q : A // e.eqv.r (c.value a p) q} := by
  let f (x : ↥(c.outputSet a p p')) : {q : A // e.eqv.r (c.value a p) q} :=
    ⟨x.val,c.outputSet_class e p p' he x.val x.property⟩
  have hi : Function.Injective f := fun x y h => by
    apply Subtype.ext
    exact congrArg (fun (z : {q : A // e.eqv.r (c.value a p) q}) => z.val) h
  have h := Finite.card_le_of_injective f hi
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

theorem LinearContext.outputSet_card_two {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (p p' : H → A) (h : c.BoolSensitive a p p') (i : H) :
    2 ≤ (c.outputSet a p p').card := by
  classical
  let x := c.boolValue a p p' (fun _ => true)
  have hx : x ≠ c.value a p := by
    intro he
    have hh := congrFun (h _ he) i
    contradiction
  have hm : x ∈ c.outputSet a p p' := (c.mem_outputSet _ _ _ _).mpr ⟨_,rfl⟩
  have hs : {x,c.value a p} ⊆ c.outputSet a p p' := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hm
    · exact c.base_mem_outputSet a p p'
  have hc := Finset.card_le_card hs
  simpa [hx] using hc

variable {f : S.Symbol} {H : Fin (S.arity f) → Type}

omit [Fintype A] in
theorem LinearContext.boolValue_fork (a : Algebra S A) (cs : ∀ i, LinearContext S (H i))
    (p p' : Sigma H → A) (u : Sigma H → Bool) :
    (LinearContext.fork f cs).boolValue a p p' u =
      a.op f (fun i => (cs i).boolValue a (fun k => p ⟨i,k⟩) (fun k => p' ⟨i,k⟩)
        (fun k => u ⟨i,k⟩)) := rfl

theorem LinearContext.outputSet_fork (a : Algebra S A) (cs : ∀ i, LinearContext S (H i))
    (p p' : Sigma H → A) :
    (LinearContext.fork f cs).outputSet a p p' = forkValues (a.op f)
      (fun i => (cs i).outputSet a (fun k => p ⟨i,k⟩) (fun k => p' ⟨i,k⟩)) := by
  classical
  ext q
  rw [mem_outputSet,mem_forkValues]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,fun i => (mem_outputSet _ _ _ _ _).mpr ⟨fun k => u ⟨i,k⟩,rfl⟩,hu⟩
  · rintro ⟨v,hv,he⟩
    have hh (i) : ∃ u, (cs i).boolValue a (fun k => p ⟨i,k⟩) (fun k => p' ⟨i,k⟩) u = v i :=
      (mem_outputSet _ _ _ _ _).mp (hv i)
    choose u hu using hh
    exact ⟨fun x => u x.1 x.2,by rw [boolValue_fork]; simpa only [hu] using he⟩

omit [Fintype A] in
theorem LinearContext.fork_sensitive_child (a : Algebra S A) (cs : ∀ i, LinearContext S (H i))
    (p p' : Sigma H → A) (hs : (LinearContext.fork f cs).BoolSensitive a p p')
    (i : Fin (S.arity f)) :
    (cs i).BoolSensitive a (fun k => p ⟨i,k⟩) (fun k => p' ⟨i,k⟩) := by
  intro u he
  let v : Sigma H → Bool := fun x => if h : x.1=i then u (h ▸ x.2) else false
  have hv : (LinearContext.fork f cs).boolValue a p p' v =
      (LinearContext.fork f cs).value a p := by
    rw [boolValue_fork, LinearContext.value]
    congr 1
    funext j
    by_cases hj : j=i
    · subst j
      simpa [v] using he
    · simpa only [v,dif_neg hj] using (cs j).boolValue_false a _ _
  have hh := hs _ hv
  funext x
  simpa [v] using congrFun hh ⟨i,x⟩

theorem LinearContext.fork_output_unique_base (a : Algebra S A)
    (cs : ∀ i, LinearContext S (H i)) (p p' : Sigma H → A)
    (hs : (LinearContext.fork f cs).BoolSensitive a p p')
    (v : Fin (S.arity f) → A)
    (hv : ∀ i, v i ∈ (cs i).outputSet a (fun k => p ⟨i,k⟩) (fun k => p' ⟨i,k⟩))
    (he : a.op f v = (LinearContext.fork f cs).value a p) :
    v = fun i => (cs i).value a (fun k => p ⟨i,k⟩) := by
  classical
  have hh (i) : ∃ u, (cs i).boolValue a (fun k => p ⟨i,k⟩) (fun k => p' ⟨i,k⟩) u = v i :=
    (mem_outputSet _ _ _ _ _).mp (hv i)
  choose us hu using hh
  let u : Sigma H → Bool := fun x => us x.1 x.2
  have hbase : u = fun _ => false := hs u (by rw [boolValue_fork]; simpa only [u,hu] using he)
  funext i
  have hUi : us i = fun _ => false :=
    funext fun k => congrFun hbase ⟨i,k⟩
  simpa only [hUi,LinearContext.boolValue_false] using (hu i).symm

end P10
