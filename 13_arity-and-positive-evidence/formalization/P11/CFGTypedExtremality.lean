import P11.CFGLiteralShortest
import P11.LocalPeriodSamePhase

/-! The lexicographic size/number-of-nodes minimization for the
unextended positive binary grammar is the no-literal special case
of the existing height theorem. No added derivations are used. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid LiteralExtension

variable {N A M : Type*} [Monoid M] {G : BinaryCFG N A} {X : N}

namespace Parse

private abbrev noLiteral : Rules N A := fun _ _ => False

private def unlift : {X : N} → Deriv G noLiteral X → Parse G X
  | _, .leaf h => .leaf h
  | _, .lit h _ => h.elim
  | _, .unit h q => .unit h (unlift q)
  | _, .fork h q r => .fork h (unlift q) (unlift r)

private theorem unlift_yield (p : Deriv G noLiteral X) : (unlift p).yield=p.yield := by
  induction p with
  | lit h _ => exact h.elim
  | leaf | unit | fork => simp_all [unlift,yield,Deriv.yield]

private theorem unlift_height (p : Deriv G noLiteral X) : (unlift p).height=p.height := by
  induction p with
  | lit h _ => exact h.elim
  | leaf | unit | fork => simp_all [unlift,height,Deriv.height]

/-- Minimize literal yield length within a realized type, then
minimize the number of derivation nodes. -/
theorem exists_typed_shortest_bounded_height [Fintype N] [Fintype M] (p : Parse G X)
    (s : FreeMonoid A →* M) :
    ∃ q : Parse G X, s (ofList q.yield)=s (ofList p.yield) ∧ q.typedShortest s ∧
      q.height≤Fintype.card N*Fintype.card M := by
  obtain ⟨q,hq,hbest⟩ := Deriv.exists_best s (Deriv.lift (R:=noLiteral) p)
  have hType : s (ofList (unlift q).yield)=s (ofList p.yield) := by
    simpa only [Deriv.eval,Deriv.lift_yield,unlift_yield] using hq
  refine ⟨unlift q,hType,?_,?_⟩
  · intro t ht
    rw [unlift_yield]
    have ht' : (Deriv.lift (R:=noLiteral) t).eval s=q.eval s := by
      simpa only [Deriv.eval,Deriv.lift_yield,unlift_yield] using ht
    simpa only [Deriv.lift_yield] using hbest.shortest _ ht'
  · rw [unlift_height]
    exact hbest.height_le s

end Parse
end P11.FixedTyping.BinaryCFG
