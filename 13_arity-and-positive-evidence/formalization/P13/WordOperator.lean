import P13.NativeOrdinaryReverse
import P13.NativeOrdinaryCharacter
import Mathlib.Tactic.FinCases
import P11.DirectWordReconstruction

/-! The word operator Rec_s of the edition of 24 December 2026, with the
printed rules (S), (U), (L), (B), and its equality in language with the
tuple operators at fan-out one, for every rank cap at least two and
without a rank cap. No promise on the finite data is used. -/
namespace P13.WordOperator
open P11.FixedTyping P13.TupleContext P13.MCFG P13.MCFG.TupleLearning
open P13.MCFG.TupleLearning.NativeLearner

variable {A S : Type*} [Semigroup S]

def Observed (K : Finset (Word A)) (x : Word A) : Prop := ∃ u v, u*x*v∈K

theorem Observed.left {K : Finset (Word A)} {x y : Word A} (h : Observed K (x*y)) : Observed K x := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u,y*v,by simpa only [mul_assoc] using h⟩

theorem Observed.right {K : Finset (Word A)} {x y : Word A} (h : Observed K (x*y)) : Observed K y := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u*x,v,by simpa only [mul_assoc] using h⟩

/-- Positive derivations from the name of an observed positive factor:
a literal letter, a link between factors of equal type in a common
observed context, or a split into two positive factors. -/
inductive Derives (s : PosWord A →ₙ* S) (K : Finset (Word A)) : PosWord A → PosWord A → Prop
  | letter {x : PosWord A} (a : A) : x.val=FreeMonoid.of a → Observed K x.val → Derives s K x x
  | link {x z y : PosWord A} (u v : Word A) : s x=s z → u*x.val*v∈K → u*z.val*v∈K →
      Derives s K z y → Derives s K x y
  | split {x z y w : PosWord A} : Observed K (x*z).val → Derives s K x y → Derives s K z w →
      Derives s K (x*z) (y*w)

/-- The start rules. The empty word is generated exactly when it is a datum. -/
def Generates (s : PosWord A →ₙ* S) (K : Finset (Word A)) (w : Word A) : Prop :=
  (∃ x y : PosWord A, x.val∈K ∧ y.val=w ∧ Derives s K x y) ∨ (w=1 ∧ (1 : Word A)∈K)

section FromTuples
variable {s : PosWord A →ₙ* S} {K : Finset (Word A)}

private theorem render_ne {r : ℕ} {arity : Fin r → ℕ} (xs : (i : Fin r) → Tuple A (arity i))
    (q : MCFG.Symbol A arity) : MCFG.Symbol.render xs q≠1 := by
  cases q with
  | inl a => exact FreeMonoid.of_ne_one a
  | inr v => exact (xs v.1 v.2).property

/-- Read the pieces of a decomposition in output order: letters are
emitted, child names are left to their own derivations. -/
private theorem pieces {r : ℕ} {arity : Fin r → ℕ} (xs ws : (i : Fin r) → Tuple A (arity i))
    (ih : ∀ i j, Derives s K (xs i j) (ws i j)) (ps : List (MCFG.Symbol A arity)) (hp : ps≠[]) :
    ∀ x y : PosWord A, x.val=spell xs ps → y.val=spell ws ps → Observed K x.val → Derives s K x y := by
  have one (q : MCFG.Symbol A arity) (x y : PosWord A) (hx : x.val=MCFG.Symbol.render xs q)
      (hy : y.val=MCFG.Symbol.render ws q) (ho : Observed K x.val) : Derives s K x y := by
    cases q with
    | inl a =>
      have he : x=y := Subtype.ext (hx.trans hy.symm)
      subst he
      exact .letter a hx ho
    | inr v =>
      have h1 : x=xs v.1 v.2 := Subtype.ext hx
      have h2 : y=ws v.1 v.2 := Subtype.ext hy
      rw [h1,h2]
      exact ih _ _
  induction ps with
  | nil => exact (hp rfl).elim
  | cons q ps rest =>
    intro x y hx hy ho
    by_cases he : ps=[]
    · subst he
      exact one q x y (by rw [hx]; exact mul_one _) (by rw [hy]; exact mul_one _) ho
    · let x₁ : PosWord A := ⟨MCFG.Symbol.render xs q,render_ne xs q⟩
      let y₁ : PosWord A := ⟨MCFG.Symbol.render ws q,render_ne ws q⟩
      let x₂ : PosWord A := ⟨spell xs ps,positive_spelling xs he⟩
      let y₂ : PosWord A := ⟨spell ws ps,positive_spelling ws he⟩
      have h1 : x=x₁*x₂ := Subtype.ext hx
      have h2 : y=y₁*y₂ := Subtype.ext hy
      rw [h1] at ho
      rw [h1,h2]
      exact .split ho (one q x₁ y₁ rfl rfl ho.left) (rest he x₂ y₂ rfl rfl ho.right)

theorem tuple_to_word {R : ℕ} {dst : Fin 1} {x y : Objects A 1 dst}
    (h : PrintedDerives s K R x y) : ∀ i, Derives s K (x i) (y i) := by
  induction h with
  | @link dst x z out E _ ht hx hz _ ih =>
    intro i
    obtain rfl : dst=0 := Subsingleton.elim _ _
    obtain rfl : i=(0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    have h1 : E.left*(x (0 : Fin 1)).val*E.right∈K := by
      have h := fill_one (A:=A) E x
      exact h ▸ hx
    have h2 : E.left*(z (0 : Fin 1)).val*E.right∈K := by
      have h := fill_one (A:=A) E z
      exact h ▸ hz
    exact .link E.left E.right (congrFun ht (0 : Fin 1)) h1 h2 (ih (0 : Fin 1))
  | @decomposition r src dst p ys vs E _ hObs _ ih =>
    intro i
    obtain rfl : dst=0 := Subsingleton.elim _ _
    obtain rfl : i=(0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    have h1 : E.left*(p.val.eval ys (0 : Fin 1)).val*E.right∈K := by
      have h := fill_one (A:=A) E (p.val.eval ys)
      exact h ▸ hObs
    exact pieces ys vs ih _ (p.val.positive (0 : Fin 1)) _ _ rfl rfl ⟨_,_,h1⟩

end FromTuples

section ToTuples
variable {s : PosWord A →ₙ* S} {K : Finset (Word A)}

private abbrev fan1 : Fin 1 := root (f:=1) (by decide)

private def letterOperation (a : A) : Operation A 0 Fin.elim0 fan1 := by
  let p : MCFG.Rule A 1 (fun (i : Fin 0) => (Fin.elim0 i : Fin 1).val+1) := {
    body := fun _ => [Sum.inl a]
    positive := fun _ h => List.cons_ne_nil _ _ h
    linear := List.Perm.refl _ }
  refine ⟨p,(fun i => Fin.elim0 i),?_⟩
  intro i pre suf v
  exact Fin.elim0 v.1

private def splitOperation : Operation A 2 (fun _ => fan1) fan1 := by
  let p : MCFG.Rule A 1 (fun (_ : Fin 2) => 1) := {
    body := fun _ => [Sum.inr ⟨0,0⟩,Sum.inr ⟨1,0⟩]
    positive := fun _ h => List.cons_ne_nil _ _ h
    linear := by
      have h : readVars (List.ofFn (fun _ : Fin 1 => ([Sum.inr ⟨0,0⟩,Sum.inr ⟨1,0⟩] :
          List (MCFG.Symbol A (fun (_ : Fin 2) => 1))))).flatten=enumerate (fun (_ : Fin 2) => 1) := rfl
      rw [h] }
  refine ⟨p,?_,?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i pre suf v w h
    have hl := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil,p] at hl
    have hpre : pre=[] := List.length_eq_zero_iff.mp (by omega)
    subst hpre
    have h' : ([Sum.inr ⟨0,0⟩,Sum.inr ⟨1,0⟩] : List (MCFG.Symbol A (fun (_ : Fin 2) => 1)))=
        Sum.inr v::Sum.inr w::suf := h
    obtain ⟨h1,h2⟩ := List.cons.inj h'
    obtain ⟨h2,_⟩ := List.cons.inj h2
    rw [←Sum.inr.inj h1,←Sum.inr.inj h2]
    decide

private theorem decomposed {R r : ℕ} {src : Fin r → Fin 1} (hr : r≤R)
    (p : Operation A r src fan1) (ys vs : ∀ j, Objects A 1 (src j)) {x y : PosWord A}
    (hx : p.val.eval ys=fun _ => x) (hy : p.val.eval vs=fun _ => y) (ho : Observed K x.val)
    (ih : ∀ j, PrintedDerives s K R (ys j) (vs j)) :
    PrintedDerives s K R (dst:=fan1) (fun _ => x) (fun _ => y) := by
  obtain ⟨u,v,h⟩ := ho
  let E : TupleContext A 1 := ⟨u,Fin.elim0,v⟩
  have hFill : E.fill (p.val.eval ys)∈K := by
    rw [hx,fill_one]
    exact h
  have h := PrintedDerives.decomposition (s:=s) (K:=K) (R:=R) p ys vs E hr hFill ih
  rwa [hx,hy] at h

theorem word_to_tuple {R : ℕ} (hR : 2≤R) {x y : PosWord A} (h : Derives s K x y) :
    PrintedDerives s K R (dst:=fan1) (fun _ => x) (fun _ => y) := by
  induction h with
  | @letter x a hx ho =>
    refine decomposed (Nat.zero_le _) (letterOperation a) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) ?_ ?_ ho (fun i => Fin.elim0 i)
    · funext i
      exact Subtype.ext ((mul_one _).trans hx.symm)
    · funext i
      exact Subtype.ext ((mul_one _).trans hx.symm)
  | @link x z y u v ht hx hz _ ih =>
    by_cases he : x=z
    · rw [he]; exact ih
    · let E : TupleContext A 1 := ⟨u,Fin.elim0,v⟩
      refine .link (z:=fun _ => z) E ?_ ?_ ?_ ?_ ih
      · intro h
        exact he (congrFun h (0 : Fin 1))
      · funext i; exact ht
      · change E.fill (fun _ => x)∈K
        rw [fill_one]; exact hx
      · change E.fill (fun _ => z)∈K
        rw [fill_one]; exact hz
  | @split x z y w ho _ _ ih₁ ih₂ =>
    let ys : (j : Fin 2) → Objects A 1 fan1 := fun j => fun _ => if j=0 then x else z
    let vs : (j : Fin 2) → Objects A 1 fan1 := fun j => fun _ => if j=0 then y else w
    refine decomposed hR splitOperation ys vs ?_ ?_ ho ?_
    · funext i
      apply Subtype.ext
      change x.val*(z.val*1)=x.val*z.val
      rw [mul_one]
    · funext i
      apply Subtype.ext
      change y.val*(w.val*1)=y.val*w.val
      rw [mul_one]
    · intro j
      fin_cases j
      · exact ih₁
      · exact ih₂

/-- Binary splits suffice at fan-out one, for every finite K and every
rank cap at least two. -/
theorem word_iff_capped {R : ℕ} (hR : 2≤R) (w : Word A) :
    Generates s K w ↔ PrintedPositive (f:=1) (by decide) s K R w ∨ (w=1 ∧ (1 : Word A)∈K) := by
  constructor
  · rintro (⟨x,y,hx,hy,h⟩|h)
    · exact .inl ⟨x,y,hx,hy,word_to_tuple hR h⟩
    · exact .inr h
  · rintro (⟨x,y,hx,hy,h⟩|h)
    · exact .inl ⟨x,y,hx,hy,tuple_to_word h (0 : Fin 1)⟩
    · exact .inr h

theorem word_iff_uncapped (w : Word A) :
    Generates s K w ↔ (∃ R, PrintedPositive (f:=1) (by decide) s K R w) ∨ (w=1 ∧ (1 : Word A)∈K) := by
  constructor
  · intro h
    rcases (word_iff_capped le_rfl w).mp h with h|h
    · exact .inl ⟨2,h⟩
    · exact .inr h
  · rintro (⟨R,x,y,hx,hy,h⟩|h)
    · exact .inl ⟨x,y,hx,hy,tuple_to_word h (0 : Fin 1)⟩
    · exact .inr h

/-- The same statement for the executable grammars checked before. -/
theorem word_iff_native [Fintype A] [DecidableEq A] [DecidableEq S] {R : ℕ} (hR : 2≤R) (w : Word A) :
    Generates s K w ↔ w∈codeLanguage (ordinaryCode (f:=1) (by decide) s R K) := by
  rw [←ordinaryCode_correct,ordinary_printed_accepts_iff _ s K (by omega)]
  exact word_iff_capped hR w

end ToTuples
end P13.WordOperator
