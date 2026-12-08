import P10.BooleanBridge
import P10.ExponentialLower
import P10.CharacteristicGroup

namespace P10
open scoped BigOperators

abbrev B2 := Multiplicative (ZMod 2)

def Rooted2.fixRight {S : Signature} (r : Rooted2 S) (t : Term S) : Context S :=
  (Context.step r.symbol r.left (fun i hi =>
    if hj : i = r.right then r.rightContext.fill t else r.side i hi hj) .hole).compose
    r.leftContext

def Rooted2.fixLeft {S : Signature} (r : Rooted2 S) (t : Term S) : Context S :=
  (Context.step r.symbol r.right (fun i hi =>
    if hj : i = r.left then r.leftContext.fill t else r.side i hj hi) .hole).compose
    r.rightContext

theorem Rooted2.value_fixRight {S : Signature} (r : Rooted2 S) (a : Algebra S A)
    (t : Term S) (x : A) : (r.fixRight t).value a x = r.eval a x (t.eval a) := by
  simp only [fixRight, Context.value_compose, Context.value, eval]
  congr 1
  funext i
  by_cases hi : i = r.left <;> by_cases hj : i = r.right <;>
    simp [hi,hj,Context.eval_fill]

theorem Rooted2.value_fixLeft {S : Signature} (r : Rooted2 S) (a : Algebra S A)
    (t : Term S) (y : A) : (r.fixLeft t).value a y = r.eval a (t.eval a) y := by
  simp only [fixLeft, Context.value_compose, Context.value, eval]
  congr 1
  funext i
  by_cases hi : i = r.left <;> by_cases hj : i = r.right <;>
    simp [hi,hj,Context.eval_fill, r.distinct, Ne.symm r.distinct]

def Rooted2.precomposeEach {S : Signature} (r : Rooted2 S) (l c : Context S) :
    Rooted2 S :=
  { r with leftContext := r.leftContext.compose l, rightContext := r.rightContext.compose c }

theorem Rooted2.eval_precomposeEach {S : Signature} (r : Rooted2 S) (a : Algebra S A)
    (l c : Context S) (x y : A) :
    (r.precomposeEach l c).eval a x y = r.eval a (l.value a x) (c.value a y) := by
  simp [precomposeEach, eval, Context.value_compose]

theorem nonaffine_boolean_rooted {S : Signature.{0}} (a : Algebra S B2)
    (onto : ∀ p, ∃ t : Term S, t.eval a = p) (hna : ¬ BooleanAffine a) :
    ∃ (r : Rooted2 S) (α β γ : Bool), ∀ x y : Bool,
      r.eval a (boolGroup x) (boolGroup y) = boolGroup (((x ^^ α) && (y ^^ β)) ^^ γ) := by
  classical
  choose term hterm using onto
  obtain ⟨f,i,j,v,hij,α,β,γ,h⟩ := nonaffine_observer_has_binary_boolean_restriction a hna
  let r : Rooted2 S :=
    ⟨f,i,j,hij,fun k _ _ => term (boolGroup (v k)),.hole,.hole⟩
  refine ⟨r,α,β,γ,fun x y => ?_⟩
  have hval := congrArg boolGroup (h x y)
  simp only [BoolOperationView, boolGroup_groupBool] at hval
  rw [← hval]
  simp only [r, Rooted2.eval, Context.value]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp [boolWrite,hij]
  · by_cases hj : k = j
    · subst k
      simp [boolWrite, Ne.symm hij]
    · simp [boolWrite,hi,hj,hterm]

private theorem bool_flip_right (α β γ x : Bool) (h : α ≠ γ) :
    (((x ^^ α) && ((!β) ^^ β)) ^^ γ) = !x := by
  cases α <;> cases β <;> cases γ <;> cases x <;> simp_all

private theorem bool_flip_left (α β γ y : Bool) (h : β ≠ γ) :
    ((((!α) ^^ α) && (y ^^ β)) ^^ γ) = !y := by
  cases α <;> cases β <;> cases γ <;> cases y <;> simp_all

private theorem bool_normalize (α β γ x y : Bool) :
    ((((if α = γ then x else !x) ^^ α) &&
       ((if β = γ then y else !y) ^^ β)) ^^ γ) = !γ ↔
        x = !γ ∧ y = !γ := by
  cases α <;> cases β <;> cases γ <;> cases x <;> cases y <;> decide

theorem nonaffine_boolean_conjunctive_root {S : Signature.{0}} (a : Algebra S B2)
    (onto : ∀ p, ∃ t : Term S, t.eval a = p) (hna : ¬ BooleanAffine a) :
    ∃ (r : Rooted2 S) (b : Bool), ∀ x y : B2,
      r.eval a x y = boolGroup b ↔ x = boolGroup b ∧ y = boolGroup b := by
  classical
  have hroot := nonaffine_boolean_rooted a onto hna
  choose term hterm using onto
  obtain ⟨r,α,β,γ,hr⟩ := hroot
  let d := if α = γ then r.fixLeft (term (boolGroup (!α))) else
    r.fixRight (term (boolGroup (!β)))
  have hd (hneq : α ≠ γ ∨ β ≠ γ) (x : Bool) :
      d.value a (boolGroup x) = boolGroup (!x) := by
    by_cases he : α = γ
    · have hn : β ≠ γ := hneq.resolve_left (not_not_intro he)
      simp only [d,if_pos he,Rooted2.value_fixLeft,hterm,hr,bool_flip_left _ _ _ _ hn]
    · simp only [d,if_neg he,Rooted2.value_fixRight,hterm,hr,bool_flip_right _ _ _ _ he]
  let l := if α = γ then Context.hole else d
  let c := if β = γ then Context.hole else d
  have hl (x : Bool) : l.value a (boolGroup x) = boolGroup (if α = γ then x else !x) := by
    by_cases he : α = γ
    · simp [l,he,Context.value]
    · simp [l,he,hd (.inl he)]
  have hc (x : Bool) : c.value a (boolGroup x) = boolGroup (if β = γ then x else !x) := by
    by_cases he : β = γ
    · simp [c,he,Context.value]
    · simp [c,he,hd (.inr he)]
  have hbg : Function.Injective boolGroup := fun _ _ h =>
    by simpa using congrArg groupBool h
  refine ⟨r.precomposeEach l c,!γ,fun x y => ?_⟩
  let x' := groupBool x
  let y' := groupBool y
  have hx : boolGroup x' = x := boolGroup_groupBool x
  have hy : boolGroup y' = y := boolGroup_groupBool y
  rw [← hx, ← hy]
  simp only [Rooted2.eval_precomposeEach,hl,hc,hr,hbg.eq_iff]
  exact bool_normalize α β γ _ _

theorem nonaffine_boolean_learning_lower {S : Signature.{0}} [Finite S.Symbol]
    (a : Algebra S B2) (onto : ∀ p, ∃ t : Term S, t.eval a = p)
    (hna : ¬ BooleanAffine a) :
    ∃ c : Nat, ∀ n : Nat, 1 ≤ n →
      ∃ (Q : Type) (iq : Fintype Q), letI := iq
      ∃ g : RTG S Q,
        (∀ q, g.productive q) ∧ g.ruleCount ≤ c*n+c ∧
        g.ordinaryThickness ≤ c*(n+1) ∧ 2^n ≤ g.typedThickness a ∧
        InClass a g.lang ∧
        (∀ (H : Type) (hyp : Set (Term S) → H) (out : H → Language (Term S)),
          (∀ L, InClass a L → ∃ K, CharSample hyp out L K) →
          ∀ K, CharSample hyp out g.lang K → ∃ t ∈ K, 2^n ≤ t.nodes) ∧
        (∀ (H : Type) (hyp : List (Term S) → H) (out : H → Language (Term S)),
          (∀ L, InClass a L → TxtExOn hyp out L) →
          ∀ s, Locking hyp out g.lang s → ∃ t ∈ s, 2^n ≤ t.nodes) := by
  obtain ⟨r,b,hr⟩ := nonaffine_boolean_conjunctive_root a onto hna
  have hne : boolGroup (!b) ≠ boolGroup b := by
    intro h
    have hh : !b = b := by simpa using congrArg groupBool h
    cases b <;> simp_all
  exact relative_conjunctive_exponential_lower a (.fork r) (fun _ => True)
    (fun p => p = boolGroup b)
    ⟨⟨_,rfl⟩,fun _ _ => trivial,⟨_,trivial,hne⟩,fun _ _ _ _ => trivial,
      fun x y _ _ => hr x y⟩ (fun p _ => onto p)

theorem RTG.boolean_affine_characteristic {S : Signature.{0}} {Q : Type}
    [Fintype S.Symbol] [Fintype Q] (g : RTG S Q) (a : Algebra S B2)
    (ha : BooleanAffine a) (r : Nat) (hp : ∀ q, g.productive q)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) (hsub : HSubstitutable a g.lang) :
    ∃ K : Finset (Term S), CharSample (Reconstruction.output a) id g.lang (K : Set (Term S)) ∧
      (∑ t ∈ K, t.nodes) ≤
        ((2+2^r)*2*((1+r)+r*2*(1+r))) * g.grammarSize^3 * (g.ordinaryThickness+1) := by
  have hb : ZeroProductBound B2 (Fintype.card B2) := group_card_zeroProductBound B2
  simpa [B2,Fintype.card_multiplicative,ZMod.card] using
    g.linear_characteristic_cubic a ha.wordObserver ha.wordObserver_linear r _ hb hp hr hsub

end P10
