import P10.SwitchCheckerExample
import P10.BooleanContext

namespace P10

inductive TranslationProgram (A : Type) : Type
  | hole
  | left (fixed : A) (inner : TranslationProgram A)
  | right (inner : TranslationProgram A) (fixed : A)

def TranslationProgram.eval {A : Type} (m : A → A → A) : TranslationProgram A → A → A
  | .hole, x => x
  | .left p c, x => m p (c.eval m x)
  | .right c p, x => m (c.eval m x) p

def namedConstant {A : Type} (p : A) : Term (semigroupSignature A) :=
  .node (some p) (fun i => Fin.elim0 i)

def TranslationProgram.context {A : Type} :
    TranslationProgram A → Context (semigroupSignature A)
  | .hole => .hole
  | .left p c => .step none (1 : Fin 2) (fun _ _ => namedConstant p) c.context
  | .right c p => .step none (0 : Fin 2) (fun _ _ => namedConstant p) c.context

theorem TranslationProgram.context_value {A : Type} (m : A → A → A)
    (c : TranslationProgram A) (x : A) : c.context.value (namedBinaryObserver m) x = c.eval m x := by
  induction c with
  | hole => rfl
  | left p c ih =>
    change m p (c.context.value (namedBinaryObserver m) x) = _
    rw [ih]
    rfl
  | right c p ih =>
    change m (c.context.value (namedBinaryObserver m) x) p = _
    rw [ih]
    rfl

def Context.aroundTwo {S : Signature.{0}} (c : Context S) (d : TwoContext S) : TwoContext S :=
  match c with
  | .hole => d
  | .step f i side t => .above f i side (t.aroundTwo d)

theorem Context.aroundTwo_eval {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (c : Context S) (d : TwoContext S) (x y : A) :
    (c.aroundTwo d).eval a x y = c.value a (d.eval a x y) := by
  induction c with
  | hole => rfl
  | step f i side t ih => simp [Context.aroundTwo,TwoContext.eval,Context.value,ih]

def conjunctionProgram {A : Type} (l r out : TranslationProgram A) :
    TwoContext (semigroupSignature A) :=
  out.context.aroundTwo (.fork
    ((Rooted2.binaryNode (S := semigroupSignature A) (none : Option A) rfl).precomposeEach
      l.context r.context))

theorem conjunctionProgram_eval {A : Type} (m : A → A → A)
    (l r out : TranslationProgram A) (x y : A) :
    (conjunctionProgram l r out).eval (namedBinaryObserver m) x y =
      out.eval m (m (l.eval m x) (r.eval m y)) := by
  rw [conjunctionProgram,Context.aroundTwo_eval,TranslationProgram.context_value]
  rw [TwoContext.eval,Rooted2.eval_precomposeEach,
    TranslationProgram.context_value,TranslationProgram.context_value]
  rw [Rooted2.eval_binaryNode]
  rfl

theorem conjunctionProgram_sound {A : Type} (m : A → A → A)
    (l r out : TranslationProgram A) (P R : A → Prop)
    (h : RelativeConjunction (fun x y => out.eval m (m (l.eval m x) (r.eval m y))) P R) :
    HasConjunctiveContext (namedBinaryObserver m) := by
  refine ⟨conjunctionProgram l r out,P,R,?_,fun p _ => ⟨namedConstant p,rfl⟩⟩
  have he := funext fun x => funext fun y => conjunctionProgram_eval m l r out x y
  exact he.symm ▸ h

def conjugatedBinary {A : Type} (m : A → A → A)
    (l r out : TranslationProgram A) (x y : A) : A :=
  out.eval m (m (l.eval m x) (r.eval m y))

def checkConjunction {A : Type} [Fintype A] [DecidableEq A] (g : A → A → A)
    (P R : Finset A) : Bool :=
  decide (R.Nonempty ∧ R ⊆ P ∧ (∃ p ∈ P, p ∉ R) ∧
    ∀ x y, x ∈ P → y ∈ P → g x y ∈ P ∧ (g x y ∈ R ↔ x ∈ R ∧ y ∈ R))

theorem checkConjunction_sound {A : Type} [Fintype A] [DecidableEq A]
    (g : A → A → A) (P R : Finset A) (h : checkConjunction g P R = true) :
    RelativeConjunction g (fun x => x ∈ P) (fun x => x ∈ R) := by
  unfold checkConjunction at h
  obtain ⟨hn,hsub,hpr,hall⟩ := of_decide_eq_true h
  exact ⟨hn,fun _ hx => hsub hx,hpr,fun x y hx hy => (hall x y hx hy).1,
    fun x y hx hy => (hall x y hx hy).2⟩

theorem checked_conjunctionProgram {A : Type} [Fintype A] [DecidableEq A]
    (m : A → A → A) (l r out : TranslationProgram A) (P R : Finset A)
    (h : checkConjunction (conjugatedBinary m l r out) P R = true) :
    HasConjunctiveContext (namedBinaryObserver m) :=
  conjunctionProgram_sound m l r out _ _ (checkConjunction_sound _ _ _ h)

def andThreeTable (x y : Fin 3) : Fin 3 := if x=1 ∧ y=1 then 1 else 0

theorem andThree_checker_proves_conjunctive : HasConjunctiveContext (namedBinaryObserver andThreeTable) :=
  checked_conjunctionProgram andThreeTable .hole .hole .hole {0,1} {1} (by decide)

theorem namedBinary_context_has_program {A : Type} (m : A → A → A)
    (c : Context (semigroupSignature A)) :
    ∃ p : TranslationProgram A, c.value (namedBinaryObserver m) = p.eval m := by
  induction c with
  | hole => exact ⟨.hole,rfl⟩
  | step f i side t ih =>
    obtain ⟨p,hp⟩ := ih
    cases f with
    | some c => exact Fin.elim0 i
    | none =>
      have hi (i : Fin 2) : i=0 ∨ i=1 := (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i
      change Fin 2 at i
      rcases hi i with h | h <;> subst i
      · let y := (side (1 : Fin 2) (show (1 : Fin 2) ≠ (0 : Fin 2) by decide)).eval (namedBinaryObserver m)
        refine ⟨.right p y,?_⟩
        funext x
        change m (t.value (namedBinaryObserver m) x) y = m (p.eval m x) y
        rw [hp]
      · let y := (side (0 : Fin 2) (show (0 : Fin 2) ≠ (1 : Fin 2) by decide)).eval (namedBinaryObserver m)
        refine ⟨.left y p,?_⟩
        funext x
        change m y (t.value (namedBinaryObserver m) x) = m y (p.eval m x)
        rw [hp]

theorem context_maps_mem_closed {A : Type} (m : A → A → A) (M : Set (A → A))
    (h0 : id ∈ M)
    (hL : ∀ p s, s ∈ M → (fun x => m p (s x)) ∈ M)
    (hR : ∀ p s, s ∈ M → (fun x => m (s x) p) ∈ M)
    (c : Context (semigroupSignature A)) :
    c.value (namedBinaryObserver m) ∈ M := by
  obtain ⟨p,hp⟩ := namedBinary_context_has_program m c
  rw [hp]
  clear hp
  induction p with
  | hole => exact h0
  | left p t ht => exact hL p _ ht
  | right t p ht => exact hR p _ ht

end P10
