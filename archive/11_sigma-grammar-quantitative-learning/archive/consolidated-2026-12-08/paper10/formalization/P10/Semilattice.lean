import P10.ExponentialLower

namespace P10

theorem semilattice_relative_conjunction {A : Type} (f : A → A → A) (B : A → Prop)
    (hcl : ∀ x y, B x → B y → B (f x y))
    (ha : ∀ x y z, B x → B y → B z → f (f x y) z = f x (f y z))
    (hc : ∀ x y, B x → B y → f x y = f y x)
    (hi : ∀ x, B x → f x x = x)
    (hne : ∃ x y, B x ∧ B y ∧ x ≠ y) :
    ∃ P R : A → Prop, (∀ p, P p → B p) ∧ RelativeConjunction f P R := by
  obtain ⟨x,y,hx,hy,hxy⟩ := hne
  have hp : ∃ l h, B l ∧ B h ∧ l ≠ h ∧ f l h = l := by
    by_cases he : f x y = x
    · exact ⟨x,y,hx,hy,hxy,he⟩
    · refine ⟨f x y,x,hcl x y hx hy,hx,he,?_⟩
      rw [hc _ _ (hcl x y hx hy) hx, ← ha x x y hx hx hy, hi x hx]
  obtain ⟨l,h,hl,hh,hlh,hf⟩ := hp
  have hf' : f h l = l := (hc h l hh hl).trans hf
  have hll := hi l hl
  have hhh := hi h hh
  let P := fun p => p=l ∨ p=h
  let R := fun p => p=h
  refine ⟨P,R,?_,⟨⟨h,rfl⟩,?_,⟨l,Or.inl rfl,hlh⟩,?_,?_⟩⟩
  · intro p hp
    rcases hp with rfl | rfl
    · exact hl
    · exact hh
  · intro p hp
    exact .inr hp
  · intro p q hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp [P,hll,hhh,hf,hf']
  · intro p q hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp [R,hll,hhh,hf,hf',hlh]

def Rooted2.binaryNode {S : Signature.{0}} (f : S.Symbol) (hf : S.arity f = 2) :
    Rooted2 S where
  symbol := f
  left := ⟨0,by omega⟩
  right := ⟨1,by omega⟩
  distinct := by intro h; have he := congrArg Fin.val h; change (0 : Nat) = 1 at he; omega
  side i hl hr := False.elim (by
    have hb := i.isLt
    have h0 : i.val ≠ 0 := fun h => hl (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hr (Fin.ext h)
    omega)
  leftContext := .hole
  rightContext := .hole

theorem Rooted2.semilattice_conjunctive_obstruction {S : Signature.{0}} {A : Type}
    (r : Rooted2 S) (a : Algebra S A)
    (ha : ∀ x y z, (∃ t : Term S, t.eval a = x) → (∃ t : Term S, t.eval a = y) →
      (∃ t : Term S, t.eval a = z) →
      r.eval a (r.eval a x y) z = r.eval a x (r.eval a y z))
    (hc : ∀ x y, (∃ t : Term S, t.eval a = x) → (∃ t : Term S, t.eval a = y) →
      r.eval a x y = r.eval a y x)
    (hi : ∀ x, (∃ t : Term S, t.eval a = x) → r.eval a x x = x)
    (hne : ∃ x y : Term S, x.eval a ≠ y.eval a) :
    ∃ (P R : A → Prop), RelativeConjunction (r.eval a) P R ∧
      (∀ p, P p → ∃ t : Term S, t.eval a = p) := by
  obtain ⟨u,v,huv⟩ := hne
  let B (p : A) := ∃ t : Term S, t.eval a = p
  have hcl : ∀ x y, B x → B y → B (r.eval a x y) := by
    rintro x y ⟨tx,hx⟩ ⟨ty,hy⟩
    exact ⟨r.fill tx ty,by rw [r.eval_fill,hx,hy]⟩
  obtain ⟨P,R,hreal,hrel⟩ := semilattice_relative_conjunction (r.eval a) B hcl ha hc hi
    ⟨u.eval a,v.eval a,⟨u,rfl⟩,⟨v,rfl⟩,huv⟩
  exact ⟨P,R,hrel,hreal⟩

theorem Rooted2.eval_binaryNode {S : Signature.{0}} {A : Type}
    (a : Algebra S A) (f : S.Symbol) (hf : S.arity f = 2) (x y : A) :
    (binaryNode f hf).eval a x y =
      a.op f (fun i => if i.val = 0 then x else y) := by
  simp only [Rooted2.eval, Rooted2.binaryNode]
  congr 1
  funext i
  by_cases hi : i.val = 0
  · have h : i = ⟨0,by omega⟩ := Fin.ext hi
    simp [h,hi,Context.value]
  · have hb := i.isLt
    have hk : i.val = 1 := by omega
    have h : i = ⟨1,by omega⟩ := Fin.ext hk
    have hn : i ≠ ⟨0,by omega⟩ := fun he => hi (congrArg Fin.val he)
    simp [dif_neg hn,dif_pos h,hi,Context.value]

def ObservedValue {S : Signature.{0}} {A : Type} (a : Algebra S A) (x : A) : Prop :=
  ∃ t : Term S, t.eval a = x

def BinaryOperation {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (f : S.Symbol) (x y : A) : A :=
  a.op f (fun i => if i.val = 0 then x else y)

theorem binary_semilattice_witness {S : Signature.{0}} {A : Type}
    (a : Algebra S A) (f : S.Symbol) (hf : S.arity f = 2)
    (ha : ∀ x y z, ObservedValue a x → ObservedValue a y → ObservedValue a z →
      BinaryOperation a f (BinaryOperation a f x y) z = BinaryOperation a f x (BinaryOperation a f y z))
    (hc : ∀ x y, ObservedValue a x → ObservedValue a y →
      BinaryOperation a f x y = BinaryOperation a f y x)
    (hi : ∀ x, ObservedValue a x → BinaryOperation a f x x = x)
    (hne : ∃ x y : Term S, x.eval a ≠ y.eval a) :
    ∃ (d : TwoContext S) (P R : A → Prop), RelativeConjunction (d.eval a) P R ∧
      (∀ p, P p → ObservedValue a p) := by
  let r := Rooted2.binaryNode f hf
  have he : r.eval a = BinaryOperation a f :=
    funext fun x => funext fun y => Rooted2.eval_binaryNode a f hf x y
  obtain ⟨P,R,hr,hreal⟩ := r.semilattice_conjunctive_obstruction a
    (by rw [he]; exact ha) (by rw [he]; exact hc) (by rw [he]; exact hi) hne
  exact ⟨.fork r,P,R,hr,hreal⟩

theorem binary_semilattice_exponential_lower {S : Signature.{0}} [Finite S.Symbol]
    {A : Type} [Fintype A] (a : Algebra S A) (f : S.Symbol) (hf : S.arity f = 2)
    (ha : ∀ x y z, ObservedValue a x → ObservedValue a y → ObservedValue a z →
      BinaryOperation a f (BinaryOperation a f x y) z = BinaryOperation a f x (BinaryOperation a f y z))
    (hc : ∀ x y, ObservedValue a x → ObservedValue a y →
      BinaryOperation a f x y = BinaryOperation a f y x)
    (hi : ∀ x, ObservedValue a x → BinaryOperation a f x x = x)
    (hne : ∃ x y : Term S, x.eval a ≠ y.eval a) :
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
          ∀ s, Locking hyp out g.lang s → ∃ t ∈ s, 2^n ≤ t.nodes) :=
  let h := binary_semilattice_witness a f hf ha hc hi hne
  let P := h.choose_spec.choose
  let R := h.choose_spec.choose_spec.choose
  relative_conjunctive_exponential_lower a h.choose P R
    h.choose_spec.choose_spec.choose_spec.1 h.choose_spec.choose_spec.choose_spec.2

end P10
