import P10.FiniteGround
import P10.Cancellation

namespace P10

theorem Term.nodes_ge_two_iff_arity {S : Signature.{0}} (f : S.Symbol)
    (cs : Fin (S.arity f) → Term S) :
    2 ≤ (Term.node f cs).nodes ↔ 0 < S.arity f := by
  rw [Term.nodes_node]
  constructor
  · intro h
    by_contra! hn
    have hz : (∑ i, (cs i).nodes) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact False.elim (by have := i.isLt; omega)
    omega
  · intro hf
    let i : Fin (S.arity f) := ⟨0,hf⟩
    have hs : (cs i).nodes ≤ ∑ j, (cs j).nodes :=
      Finset.single_le_sum (f := fun j => (cs j).nodes) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hp := (cs i).nodes_pos
    omega

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def finiteNonleaf (a : Algebra S A) : Finset A :=
  ((Finset.univ : Finset S.Symbol).filter (fun f => 0 < S.arity f)).biUnion fun f =>
    ((Finset.univ : Finset (Fin (S.arity f) → A)).filter
      (fun v => ∀ i, v i ∈ finiteGround a)).image (a.op f)

theorem mem_finiteNonleaf (a : Algebra S A) (x : A) :
    x ∈ finiteNonleaf a ↔ NonleafValues a x := by
  have he : x ∈ finiteNonleaf a ↔ ∃ f v, 0 < S.arity f ∧
      (∀ i, v i ∈ finiteGround a) ∧ a.op f v = x := by simp [finiteNonleaf]
  rw [he]
  constructor
  · rintro ⟨f,v,hf,hv,rfl⟩
    choose t ht using fun i => (mem_finiteGround a (v i)).mp (hv i)
    exact ⟨.node f t,(Term.nodes_ge_two_iff_arity _ _).mpr hf,
      congrArg (a.op f) (funext ht)⟩
  · rintro ⟨⟨f,t⟩,hn,rfl⟩
    exact ⟨f,_,(Term.nodes_ge_two_iff_arity _ _).mp hn,
      fun i => (mem_finiteGround _ _).mpr ⟨t i,rfl⟩,rfl⟩

end
end P10
