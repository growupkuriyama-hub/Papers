import P10.Conjunction

namespace P10

universe u

structure Rooted2 (S : Signature.{u}) where
  symbol : S.Symbol
  left : Fin (S.arity symbol)
  right : Fin (S.arity symbol)
  distinct : left ≠ right
  side : (i : Fin (S.arity symbol)) → i ≠ left → i ≠ right → Term S
  leftContext : Context S
  rightContext : Context S

def Rooted2.fill {S : Signature.{u}} (r : Rooted2 S) (x y : Term S) : Term S :=
  .node r.symbol fun i =>
    if h : i = r.left then r.leftContext.fill x
    else if k : i = r.right then r.rightContext.fill y else r.side i h k

def Rooted2.eval {S : Signature.{u}} (a : Algebra S A) (r : Rooted2 S)
    (x y : A) : A :=
  a.op r.symbol fun i =>
    if h : i = r.left then r.leftContext.value a x
    else if k : i = r.right then r.rightContext.value a y else (r.side i h k).eval a

theorem Rooted2.eval_fill {S : Signature.{u}} (a : Algebra S A) (r : Rooted2 S)
    (x y : Term S) : (r.fill x y).eval a = r.eval a (x.eval a) (y.eval a) := by
  simp only [fill, eval, Term.eval]
  congr 1
  funext i
  by_cases h : i = r.left <;> by_cases k : i = r.right <;>
    simp [h, k, Ne.symm r.distinct, Context.eval_fill]

theorem Context.value_compose {S : Signature.{u}} (a : Algebra S A)
    (c d : Context S) (x : A) :
    (c.compose d).value a x = c.value a (d.value a x) := by
  induction c with
  | hole => rfl
  | step f j side c ih => simp only [compose, value, ih]

def Rooted2.precompose {S : Signature.{u}} (r : Rooted2 S) (c : Context S) :
    Rooted2 S :=
  { r with leftContext := r.leftContext.compose c,
           rightContext := r.rightContext.compose c }

theorem Rooted2.eval_precompose {S : Signature.{u}} (a : Algebra S A)
    (r : Rooted2 S) (c : Context S) (x y : A) :
    (r.precompose c).eval a x y = r.eval a (c.value a x) (c.value a y) := by
  simp [precompose, eval, Context.value_compose]

-- Walk down the common path of the two holes until their first split.
inductive TwoContext (S : Signature.{u}) : Type u
  | fork (r : Rooted2 S)
  | above (f : S.Symbol) (j : Fin (S.arity f))
      (side : (i : Fin (S.arity f)) → i ≠ j → Term S)
      (inner : TwoContext S)

def TwoContext.fill {S : Signature.{u}} : TwoContext S → Term S → Term S → Term S
  | .fork r, x, y => r.fill x y
  | .above f j side d, x, y =>
    .node f fun i => if hi : i = j then d.fill x y else side i hi

def TwoContext.eval {S : Signature.{u}} (a : Algebra S A) :
    TwoContext S → A → A → A
  | .fork r, x, y => r.eval a x y
  | .above f j side d, x, y =>
    a.op f fun i => if hi : i = j then d.eval a x y else (side i hi).eval a

def TwoContext.split {S : Signature.{u}} : TwoContext S → Context S × Rooted2 S
  | .fork r => (.hole, r)
  | .above f j side d =>
    let (c,r) := d.split
    (.step f j side c, r)

theorem TwoContext.fill_split {S : Signature.{u}} (d : TwoContext S)
    (x y : Term S) : d.fill x y = d.split.1.fill (d.split.2.fill x y) := by
  induction d with
  | fork r => rfl
  | above f j side d ih =>
    rcases hs : d.split with ⟨c,r⟩
    simp [hs, split, fill, Context.fill] at ih ⊢
    rw [ih]

theorem TwoContext.eval_split {S : Signature.{u}} (a : Algebra S A)
    (d : TwoContext S) (x y : A) :
    d.eval a x y = d.split.1.value a (d.split.2.eval a x y) := by
  induction d with
  | fork r => rfl
  | above f j side d ih =>
    rcases hs : d.split with ⟨c,r⟩
    simp [hs, split, eval, Context.value] at ih ⊢
    rw [ih]

theorem TwoContext.relative_root {S : Signature.{u}} {A : Type}
    (a : Algebra S A) (d : TwoContext S) (P R : A → Prop)
    (h : RelativeConjunction (d.eval a) P R)
    (real : ∀ p, P p → ∃ t : Term S, t.eval a = p) :
    ∃ (r : Rooted2 S) (P' R' : A → Prop),
      RelativeConjunction (r.eval a) P' R' ∧
        (∀ p, P' p → ∃ t : Term S, t.eval a = p) := by
  have he (x y : A) : d.eval a x y = d.split.1.value a (d.split.2.eval a x y) :=
    d.eval_split a x y
  -- Use the projections explicitly so the relation retains its exact carrier.
  let C := d.split.1
  let F := d.split.2
  have h' : RelativeConjunction (fun x y => C.value a (F.eval a x y)) P R := by
    have he' : d.eval a = fun x y => C.value a (F.eval a x y) :=
      funext fun x => funext fun y => he x y
    exact he' ▸ h
  let P' := pairImage (F.eval a) P
  let R' := fun p => P' p ∧ R (C.value a p)
  refine ⟨F.precompose C, P', R', ?_, ?_⟩
  · have hh := relative_conjunction_root_algebra (F.eval a) (C.value a) P R h'
    have he' : (F.precompose C).eval a =
        fun p q => F.eval a (C.value a p) (C.value a q) :=
      funext fun x => funext fun y => F.eval_precompose a C x y
    rw [he']
    exact hh
  · rintro p ⟨x, y, hx, hy, rfl⟩
    obtain ⟨tx, htx⟩ := real x hx
    obtain ⟨ty, hty⟩ := real y hy
    exact ⟨F.fill tx ty, by rw [F.eval_fill, htx, hty]⟩

end P10
