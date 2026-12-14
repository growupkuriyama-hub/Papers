import P13.MCFGAnnotation

/-! Split a decorated run through the original linear rule.
The decoration and both NFA endpoints of each child component
are retained. Two parallel transitions reading the same original
letter can therefore carry different emission records. -/
namespace P13.MCFG.ErasedPath
open P11.FixedTyping

variable {A B Q : Type*} {k d : ℕ} {arity : Fin k→ℕ}

def erase (f : B→A) : Symbol B arity→Symbol A arity := Sum.map f id

abbrev Piece (B Q : Type*) := List B × (Q×Q)
abbrev Named (B Q : Type*) {k : ℕ} (arity : Fin k→ℕ) := Var arity × Piece B Q

inductive Trace (f : B→A) (E : Q→B→Q→Prop) (xs : ∀ i,Tuple A (arity i)) :
    Q → List (Symbol A arity) → Q → List B → List (Named B Q arity) → Prop
  | nil (p : Q) : Trace f E xs p [] p [] []
  | letter {p r q : Q} {a : A} {b : B} {ps : List (Symbol A arity)} {z : List B}
      {keys : List (Named B Q arity)} :
      f b=a → E p b r → Trace f E xs r ps q z keys →
      Trace f E xs p (Sum.inl a::ps) q (b::z) keys
  | child {p r q : Q} {v : Var arity} {ps : List (Symbol A arity)} {u z : List B}
      {keys : List (Named B Q arity)} :
      u.map f=(xs v.1 v.2).val.toList → Path E p u r → Trace f E xs r ps q z keys →
      Trace f E xs p (Sum.inr v::ps) q (u++z) ((v,(u,(p,r)))::keys)

theorem trace_exists (f : B→A) (E : Q→B→Q→Prop) (xs : ∀ i,Tuple A (arity i))
    {p q : Q} (ps : List (Symbol A arity)) (z : List B)
    (h : Path E p z q) (hz : z.map f=(spell xs ps).toList) :
    ∃ keys, Trace f E xs p ps q z keys := by
  induction ps generalizing p z with
  | nil =>
    have he : z=[] := List.map_eq_nil_iff.mp hz
    subst z
    cases h
    exact ⟨[],.nil _⟩
  | cons v ps ih =>
    rw [spell_cons,FreeMonoid.toList_mul] at hz
    obtain ⟨u,z,rfl,hu,hz⟩ := List.map_eq_append_iff.mp hz
    obtain ⟨r,hU,hZ⟩ := h.split u z
    obtain ⟨ks,hK⟩ := ih z hZ hz
    cases v with
    | inl a =>
      cases u with
      | nil => cases hu
      | cons b u =>
        change f b :: u.map f = [a] at hu
        injection hu with hB hnil
        have he := List.map_eq_nil_iff.mp hnil
        subst u
        exact ⟨ks,.letter hB hU.single hK⟩
    | inr v => exact ⟨_,.child hu hU hK⟩

theorem Trace.keys {f : B→A} {E : Q→B→Q→Prop} {xs : ∀ i,Tuple A (arity i)}
    {p q : Q} {ps : List (Symbol A arity)} {z : List B} {keys : List (Named B Q arity)}
    (h : Trace f E xs p ps q z keys) : keys.map Prod.fst=readVars ps := by
  induction h with
  | nil => rfl
  | letter _ _ _ ih => exact ih
  | child _ _ _ ih => simp only [List.map_cons,readVars,ih]

theorem Trace.child_path {f : B→A} {E : Q→B→Q→Prop} {xs : ∀ i,Tuple A (arity i)}
    {p q : Q} {ps : List (Symbol A arity)} {z : List B} {keys : List (Named B Q arity)}
    (h : Trace f E xs p ps q z keys) {v : Named B Q arity} (hv : v∈keys) :
    v.2.1.map f=(xs v.1.1 v.1.2).val.toList ∧ Path E v.2.2.1 v.2.1 v.2.2.2 := by
  induction h with
  | nil => simp at hv
  | letter _ _ _ ih => exact ih hv
  | child he hP _ ih =>
    rcases List.mem_cons.mp hv with rfl|hh
    · exact ⟨he,hP⟩
    · exact ih hh

theorem Trace.rebuild {f : B→A} {E : Q→B→Q→Prop} {xs : ∀ i,Tuple A (arity i)}
    {p q : Q} {ps : List (Symbol A arity)} {z : List B} {keys : List (Named B Q arity)}
    (h : Trace f E xs p ps q z keys)
    (ys : ∀ i, Tuple B (arity i)) (jump : Var arity→Q×Q)
    (compat : ∀ t∈keys, (ys t.1.1 t.1.2).val.toList=t.2.1 ∧ jump t.1=t.2.2) :
    ∃ row : List (Symbol B arity), row.map (erase f)=ps ∧
      LocalRun E jump p row q ∧ (spell ys row).toList=z := by
  induction h with
  | nil p => exact ⟨[],rfl,.nil p,rfl⟩
  | @letter p r q a b ps z keys hB hE _ ih =>
    obtain ⟨row,hR,hRun,hZ⟩ := ih compat
    refine ⟨Sum.inl _ :: row,?_ , .cons hE hRun,?_⟩
    · simp only [List.map_cons,hR]
      exact congrArg (· :: ps) (congrArg Sum.inl hB)
    · simpa only [spell_cons,FreeMonoid.toList_mul,Symbol.render,FreeMonoid.toList_of,
        List.singleton_append] using congrArg (_ :: ·) hZ
  | @child p r q v ps u z keys he hP hT ih =>
    obtain ⟨row,hR,hRun,hZ⟩ := ih (fun t ht => compat t (List.mem_cons_of_mem _ ht))
    obtain ⟨hWord,hEnds⟩ := compat _ List.mem_cons_self
    have hh : (jump v).2=r := congrArg Prod.snd hEnds
    have hv : (jump v).1=p := congrArg Prod.fst hEnds
    rw [←hh] at hRun
    have h' := LocalRun.child (v:=v) hRun
    rw [hv] at h'
    refine ⟨Sum.inr v::row,congrArg (Sum.inr v::·) hR,h',?_⟩
    simp only [spell_cons,FreeMonoid.toList_mul,Symbol.render,hZ]
    exact congrArg (· ++ z) hWord

end P13.MCFG.ErasedPath
