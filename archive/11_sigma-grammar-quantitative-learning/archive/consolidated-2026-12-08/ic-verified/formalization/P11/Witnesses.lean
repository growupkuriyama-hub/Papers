import P11.Reconstruction

namespace P11
universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S}
variable {ops : Set (TypedOp O B h)} {N : S → Type n}

/-- The observation conditions for the semantic simulation in Theorem 3.5.
    This does not yet construct the observations, or bound their number/size. -/
structure Witnesses (C : Candidates ops obs) (D : Set (O obs))
    (G : Grammar h N obs) where
  rep : (i : S) → N i → C.Available i
  init : ∀ X ∈ G.initial, (rep obs X).val ∈ D
  witnessed : ∀ r ∈ G.rules,
    r.op ∈ C.funs ∧
    ∃ hv : r.op.eval (fun j => (rep _ (r.rhs j)).val) ∈ C.sub r.op.out,
      C.edge D ⟨_, hv⟩ (rep _ r.lhs)

namespace Witnesses
variable {C : Candidates ops obs} {D : Set (O obs)} {G : Grammar h N obs}
variable (W : Witnesses C D G)

def classAt (i : S) (X : N i) : C.Nonterm D i :=
  Quotient.mk _ (W.rep i X)

theorem simulates {i : S} {X : N i} {x : O i} (d : G.Derives i X x) :
    (C.reconstruct D).Derives i (W.classAt i X) x := by
  induction d with
  | step r hr xs ds ih =>
    obtain ⟨hf, hv, he⟩ := W.witnessed r hr
    let q := C.rule D r.op (fun j => W.rep _ (r.rhs j)) hv
    have hq : q ∈ (C.reconstruct D).rules := ⟨_, hf, _, hv, rfl⟩
    have hc : q.lhs = W.classAt _ r.lhs :=
      Quotient.sound (Relation.EqvGen.rel _ _ he)
    rw [← hc]
    exact Grammar.Derives.step (G := C.reconstruct D) q hq xs ih

include W in
theorem covers : G.lang ⊆ (C.reconstruct D).lang := by
  rintro x ⟨X, hx, d⟩
  exact ⟨W.classAt obs X, ⟨W.rep obs X, W.init X hx, rfl⟩, W.simulates d⟩

include W in
theorem exact_on_target {L : Set (O obs)} (he : G.lang = L) (hD : D ⊆ L)
    (hL : (termModel ops obs).Substitutable L) :
    (C.reconstruct D).lang = L := by
  apply Set.Subset.antisymm (C.soundness hD hL)
  rw [← he]
  exact W.covers

end Witnesses
end P11
