import P13.TupleInducedContext

/-! The concrete positive tuple signature of the ordinary and
reduced word-data learners. The abstract sorted lemmas now apply
without assuming an unproved closure law. -/
namespace P13.MCFG.TupleLearning
open P11.FixedTyping P13.Completion P13.TupleContext P13.SortedLearning

variable {A S : Type*} [Semigroup S] {f : ℕ}

abbrev Objects (A : Type*) (f : ℕ) (i : Fin f) := Tuple A (i.val+1)
abbrev Operation (A : Type*) {f : ℕ} (r : ℕ) (src : Fin r→Fin f) (dst : Fin f) :=
  {p : Rule A (dst.val+1) (fun i => (src i).val+1) // p.Ordered ∧ p.NonAdjacent}

private theorem render_type (s : PosWord A →ₙ* S) {r : ℕ} {arity : Fin r→ℕ}
    {a b : ∀ j, Tuple A (arity j)} (h : ∀ j, type s (a j)=type s (b j))
    (p : Symbol A arity) :
    extendTyping s (Symbol.render a p)=extendTyping s (Symbol.render b p) := by
  cases p with
  | inl c => rfl
  | inr v =>
    simp only [Symbol.render,extendTyping_pos]
    exact congrArg (fun z : S => (z : WithOne S)) (congrFun (h v.1) v.2)

private theorem spell_type (s : PosWord A →ₙ* S) {r : ℕ} {arity : Fin r→ℕ}
    {a b : ∀ j, Tuple A (arity j)} (h : ∀ j, type s (a j)=type s (b j))
    (p : List (Symbol A arity)) :
    extendTyping s (spell a p)=extendTyping s (spell b p) := by
  induction p with
  | nil => rfl
  | cons q p ih => rw [spell_cons,spell_cons,map_mul,map_mul,render_type s h,ih]

theorem apply_type (s : PosWord A →ₙ* S) {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) {a b : ∀ j, Objects A f (src j)}
    (h : ∀ j, type s (a j)=type s (b j)) :
    type s (p.val.eval a)=type s (p.val.eval b) := by
  funext k
  apply WithOne.coe_inj.mp
  change (s (p.val.eval a k) : WithOne S) = (s (p.val.eval b k) : WithOne S)
  rw [←extendTyping_pos s (p.val.eval a k),←extendTyping_pos s (p.val.eval b k)]
  exact spell_type s h (p.val.body k)

def root (hf : 0<f) : Fin f := ⟨0,hf⟩

def fillTuple {i : Fin f} (E : TupleContext A (i.val+1)) (a : Objects A f i) :
    Tuple A 1 := fun _ => ⟨E.fill a,by
      intro h
      have hz := congrArg FreeMonoid.length h
      have hP : 0<totalLength a := by
        unfold totalLength
        rw [List.ofFn_succ,List.sum_cons]
        have he : 0<(a 0).val.length := Nat.pos_of_ne_zero
          (FreeMonoid.length_eq_zero.not.mpr (a 0).property)
        omega
      rw [length_fill,FreeMonoid.length_one] at hz
      omega⟩


noncomputable def signature (hf : 0<f) (s : PosWord A →ₙ* S) :
    Signature (Objects A f) where
  root := root hf
  Ty i := Fin (i.val+1)→S
  ty := fun x => type s x
  Ctx i := TupleContext A (i.val+1)
  fill := fillTuple
  identity := ⟨1,fun i => Fin.elim0 i,1⟩
  identity_fill := fun x => by
    funext i
    apply Subtype.ext
    change (⟨1,fun j => Fin.elim0 j,1⟩ : TupleContext A 1).fill x=(x i).val
    have he : i=0 := Subsingleton.elim _ _
    subst i
    rw [fill_one,one_mul,mul_one]
  Op := Operation A
  apply := fun p => p.val.eval
  apply_type := apply_type s
  vary := fun p E xs k =>
    Classical.choose (TupleInduced.induced E (Nat.succ_pos _) (fun _ => Nat.succ_pos _) p.val p.property xs k)
  vary_fill := fun p E xs k t => by
    funext i
    apply Subtype.ext
    exact Classical.choose_spec
      (TupleInduced.induced E (Nat.succ_pos _) (fun _ => Nat.succ_pos _) p.val p.property xs k) t

def liftLang (L : Set (Word A)) : Set (Tuple A 1) := {w | (w 0).val∈L}

theorem promise (hf : 0<f) (s : PosWord A →ₙ* S) {L : Set (Word A)} {h : ℕ}
    (hfh : f≤h) (hL : SubUpTo s L h) :
    (signature hf s).Promise (liftLang L) := by
  intro i a b ht hShare
  have ha : i.val+1≤f := i.isLt
  change type s a=type s b at ht
  obtain ⟨E,haE,hbE⟩ := hShare
  have he := hL _ (Nat.succ_pos _) (ha.trans hfh) ht ⟨E,haE,hbE⟩
  refine ⟨ht,fun F => ?_⟩
  exact accept_of_equiv he F

end P13.MCFG.TupleLearning
