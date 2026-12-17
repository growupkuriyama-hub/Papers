import P11.CompileReconstruction

open P11

namespace CompileSmoke

private def h (_ : Unit) (_ : Nat) : Unit := ()

private def f : TypedOp (fun _ : Unit => Nat) (fun _ => Unit) h :=
  ⟨0, fun _ => (), (), fun _ => 7, fun _ => (), fun _ => rfl⟩

private def ops : Set (TypedOp (fun _ : Unit => Nat) (fun _ => Unit) h) := {f}

private def C : Candidates ops () where
  sub := fun _ => {7}
  subGen := by
    intro i x hx
    cases i
    change x = 7 at hx
    subst x
    exact Generated.step (ops := ops) f (show f ∈ ops from rfl) Fin.elim0 (fun j => Fin.elim0 j)
  con := fun _ => {id}
  conTerm := by
    intro i c hc
    cases i
    change c = id at hc
    subst c
    exact .hole _
  funs := ops
  funAllowed := fun _ hx => hx

private def F : CoverFamily ops () :=
  ⟨fun _ => C, fun _ => ⟨fun _ _ hx => hx, fun _ _ hx => hx, fun _ hx => hx⟩⟩

private def sample : C.Enumeration where
  sorts := [()]
  allSorts := by intro i; cases i; simp
  available := fun _ => [⟨7, rfl⟩]
  allAvailable := by
    rintro i ⟨x,hx⟩
    change x = 7 at hx
    subst x
    simp
  operations := [⟨f, rfl⟩]
  allOperations := by
    rintro ⟨g,hg⟩
    change g = f at hg
    subst g
    simp
  contexts := fun _ => [⟨id, rfl⟩]
  allContexts := by
    rintro i ⟨c,hc⟩
    change c = id at hc
    subst c
    simp
  subDecision := fun _ x => inferInstanceAs (Decidable (x = 7))

private def covers : F.ExecutableCovers where
  sample := fun _ => sample
  query := fun D x => {
    values := fun _ => [x]
    root := List.mem_cons_self
    child := by
      intro a ha j
      obtain ⟨g,hg,_,_,he⟩ := a.allowed
      change g = f at hg
      have hh : a.rule.op.arity = 0 := by
        rw [he]
        change g.arity = 0
        rw [hg]
        rfl
      have hj := j.isLt
      omega
  }

example : covers.charts.accepts {7} 7 = true := by decide
example : covers.charts.accepts ∅ 7 = false := by decide
example : covers.charts.accepts {7} 8 = false := by decide
example : covers.charts.machine.hyp [7] = {7} := by decide

end CompileSmoke
