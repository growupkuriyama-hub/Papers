import P10.Trees

namespace P10

universe u

def Context.compose {S : Signature.{u}} : Context S → Context S → Context S
  | .hole, d => d
  | .step f j side c, d => .step f j side (c.compose d)

theorem Context.fill_compose {S : Signature.{u}}
    (c d : Context S) (t : Term S) :
    (c.compose d).fill t = c.fill (d.fill t) := by
  induction c with
  | hole => rfl
  | step f j side c ih => simp only [compose, fill, ih]

def Distribution {S : Signature.{u}} (L : Term S → Prop)
    (t : Term S) (c : Context S) : Prop := L (c.fill t)

def HSubstitutable {S : Signature.{u}} (a : Algebra S A)
    (L : Term S → Prop) : Prop :=
  ∀ t u, t.eval a = u.eval a →
    (∃ c, Distribution L t c ∧ Distribution L u c) →
    Distribution L t = Distribution L u

theorem distribution_node_congruence {S : Signature.{u}}
    (L : Term S → Prop) (f : S.Symbol) (s t : Fin (S.arity f) → Term S)
    (h : ∀ i, Distribution L (s i) = Distribution L (t i)) :
    Distribution L (.node f s) = Distribution L (.node f t) := by
  suffices aux : ∀ n, n ≤ S.arity f →
      Distribution L (.node f (fun i => if i.val < n then t i else s i)) =
        Distribution L (.node f s) by
    have eq := aux (S.arity f) (Nat.le_refl _)
    simp only [Fin.isLt, if_true] at eq
    exact eq.symm
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hn
    have hlt : n < S.arity f := Nat.lt_of_succ_le hn
    let j : Fin (S.arity f) := ⟨n, hlt⟩
    let mid : Context S :=
      .step f j (fun i _ => if i.val < n then t i else s i) .hole
    have hfillS : mid.fill (s j) =
        .node f (fun i => if i.val < n then t i else s i) := by
      apply congrArg (Term.node f)
      funext i
      by_cases he : i = j
      · subst i
        simp [mid, Context.fill, j]
      · simp [mid, Context.fill, he]
    have hfillT : mid.fill (t j) =
        .node f (fun i => if i.val < n + 1 then t i else s i) := by
      apply congrArg (Term.node f)
      funext i
      by_cases he : i = j
      · subst i
        simp [mid, Context.fill, j]
      · have hv : i.val ≠ n := fun hh => he (Fin.ext hh)
        have ht : i.val < n + 1 ↔ i.val < n := by omega
        simp [mid, Context.fill, he, ht]
    calc
      _ = Distribution L (mid.fill (t j)) := by rw [hfillT]
      _ = Distribution L (mid.fill (s j)) := by
        funext c
        have H := congrFun (h j).symm (c.compose mid)
        simpa only [Distribution, Context.fill_compose] using H
      _ = _ := by rw [hfillS]; exact ih (Nat.le_of_lt hlt)

def TypeFilter {S : Signature.{u}} (a : Algebra S A) (F : A → Prop)
    (L : Term S → Prop) (t : Term S) : Prop := L t ∧ F (t.eval a)

theorem typeFilter_preserves_substitutability {S : Signature.{u}}
    (a : Algebra S A) (L : Term S → Prop) (F : A → Prop)
    (hL : HSubstitutable a L) : HSubstitutable a (TypeFilter a F L) := by
  intro s t ht hc
  obtain ⟨c, hs, ht'⟩ := hc
  have h := hL s t ht ⟨c, hs.1, ht'.1⟩
  funext d
  have hd := congrFun h d
  unfold Distribution at hd ⊢
  unfold TypeFilter
  rw [hd, d.fill_preserves_type a ht]

end P10
