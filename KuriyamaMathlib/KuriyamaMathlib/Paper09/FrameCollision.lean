import KuriyamaMathlib.CFG.CrossingRule
import KuriyamaMathlib.Families.CleanPaths

/-! The collision argument of thm:frame-total. A crossing witness carries
a production, a split position, a cut inside the marked word, and the
outer suffix. Equality of their lengths suffices to splice two witnesses.
All yields and contexts are from the actual grammar. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem equal_length_cut {a b c d : List α}
    (h : a++b=c++d) (hlen : a.length=c.length) : a=c ∧ b=d := by
  obtain ⟨t,ht,hd⟩ := append_prefix_compare h (by omega)
  have ht0 : t = [] := by
    apply List.length_eq_zero_iff.mp
    rw [ht,List.length_append] at hlen
    omega
  subst t
  exact ⟨by simpa using ht,by simpa using hd.symm⟩

theorem equal_length_suffix {a b c d : List α}
    (h : a++b=c++d) (hlen : b.length=d.length) : b=d := by
  have h' := congrArg List.length h
  simp only [List.length_append] at h'
  exact (equal_length_cut h (by omega)).2

structure CrossingWitness (R : MixedRules N α) (I : Set N)
    (P V Q : Word α) where
  A : N
  p : Word α
  q : Word α
  l : Word α
  r : Word α
  v₁ : Word α
  v₂ : Word α
  pre : List (MixedSymbol N α)
  post : List (MixedSymbol N α)
  reach : ReachingContext R I A p q
  rule : R A (pre++post)
  leftYield : RhsRealizes (LeastClosedLanguage R) pre (l++v₁)
  rightYield : RhsRealizes (LeastClosedLanguage R) post (v₂++r)
  prefixEq : P = p++l
  suffixEq : Q = r++q
  middleEq : V = v₁++v₂
  leftNe : v₁ ≠ []
  rightNe : v₂ ≠ []
  preNe : pre ≠ []

theorem CrossingRule.nonempty_witness {R : MixedRules N α} {I : Set N}
    {P V Q : Word α} (h : CrossingRule R I P V Q) :
    Nonempty (CrossingWitness R I P V Q) := by
  obtain ⟨A,p,q,l,r,v₁,v₂,pre,post,hr,hrule,hl,hy,hP,hQ,hV,h1,h2,hpre⟩ := h
  exact ⟨⟨A,p,q,l,r,v₁,v₂,pre,post,hr,hrule,hl,hy,hP,hQ,hV,h1,h2,hpre⟩⟩

theorem CrossingWitness.node_yield {R : MixedRules N α} {I : Set N}
    {P V Q : Word α} (w : CrossingWitness R I P V Q) :
    w.l++V++w.r ∈ LeastClosedLanguage R w.A := by
  apply leastClosed_closed R w.A
  refine ⟨w.pre++w.post,w.rule,?_⟩
  have h := rhs_realizes_append (LeastClosedLanguage R) w.pre w.post
    (w.l++w.v₁) (w.v₂++w.r) w.leftYield w.rightYield
  simpa only [w.middleEq,List.append_assoc] using h

theorem CrossingWitness.mix {R : MixedRules N α} {I : Set N}
    {P V Q P' Q' : Word α}
    (w : CrossingWitness R I P V Q) (w' : CrossingWitness R I P' V Q')
    (hA : w.A=w'.A) (hrule : w.pre++w.post=w'.pre++w'.post)
    (he : w.pre.length=w'.pre.length) (hd : w.v₁.length=w'.v₁.length)
    (hq : w.q=w'.q) :
    P++V++Q' ∈ grammarLanguage R I := by
  have hcut := equal_length_cut hrule he
  have hv := equal_length_cut (w.middleEq.symm.trans w'.middleEq) hd
  have hy : w.l++w.v₁++(w'.v₂++w'.r) ∈ LeastClosedLanguage R w.A := by
    apply leastClosed_closed R w.A
    refine ⟨w.pre++w.post,w.rule,?_⟩
    have hr : RhsRealizes (LeastClosedLanguage R) w.post (w'.v₂++w'.r) := by
      rw [hcut.2]
      exact w'.rightYield
    simpa only [List.append_assoc] using rhs_realizes_append (LeastClosedLanguage R)
      w.pre w.post (w.l++w.v₁) (w'.v₂++w'.r) w.leftYield hr
  have h := reaching_context_sound R I _ (leastClosed_spp R I) w.reach _ hy
  have heq : P++V++Q' = w.p++(w.l++w.v₁++(w'.v₂++w'.r))++w.q := by
    calc
      P++V++Q' = (w.p++w.l)++(w.v₁++w.v₂)++(w'.r++w'.q) :=
        congrArg (fun x : Word α × Word α × Word α => x.1++x.2.1++x.2.2)
          (Prod.ext w.prefixEq (Prod.ext w.middleEq w'.suffixEq))
      _ = _ := by simp only [List.append_assoc,hv.2,hq]
  exact heq.symm ▸ h

namespace BracketedDoubling

theorem markedPath_crossing_collision (R : MixedRules N Letter) (I : Set N)
    (j d : Nat) (p q : List Bool) (hp : p.length=d) (hq : q.length=d)
    (hL : grammarLanguage R I = deletedLanguage (j+1+d))
    (w : CrossingWitness R I (pathFrame (j+1) p).1 (singleMarkWord j) (pathFrame (j+1) p).2)
    (w' : CrossingWitness R I (pathFrame (j+1) q).1 (singleMarkWord j) (pathFrame (j+1) q).2)
    (hA : w.A=w'.A) (hrule : w.pre++w.post=w'.pre++w'.post)
    (he : w.pre.length=w'.pre.length) (hd : w.v₁.length=w'.v₁.length)
    (hs : w.q.length=w'.q.length) : p=q := by
  have h₁ := pathFrame_restore (j+1) p
  have h₂ := pathFrame_restore (j+1) q
  rw [hp,w.suffixEq] at h₁
  rw [hq,w'.suffixEq] at h₂
  have h₃ : ((pathFrame (j+1) p).1++cleanWord (j+1)++w.r)++w.q =
      ((pathFrame (j+1) q).1++cleanWord (j+1)++w'.r)++w'.q := by
    simpa only [List.append_assoc] using h₁.trans h₂.symm
  have hqs := equal_length_suffix h₃ hs
  have hm := w.mix w' hA hrule he hd hqs
  rw [hL] at hm
  have hfull : (pathFrame (j+1) p).1++singleMarkWord j++(pathFrame (j+1) q).2 ∈
      fullLanguage (j+1+p.length) := by
    rw [hp]
    exact hm.1
  exact (path_mixing j p q (hp.trans hq.symm)).mp hfull

end BracketedDoubling
end KuriyamaMathlib
