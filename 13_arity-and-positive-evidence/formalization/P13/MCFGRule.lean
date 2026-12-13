import P13.TupleContext

/-! Positive linear nondeleting MCFG rule templates. These basic
evaluation and sizing facts do not require the separate good-order
and non-adjacency hypotheses. -/
namespace P13.MCFG

open P11.FixedTyping

abbrev Var {rank : ℕ} (arity : Fin rank → ℕ) := (i : Fin rank) × Fin (arity i)
abbrev Symbol (A : Type*) {rank : ℕ} (arity : Fin rank → ℕ) := Sum A (Var arity)

variable {A : Type*} {rank d : ℕ} {arity : Fin rank → ℕ}

def enumerate (arity : Fin rank → ℕ) : List (Var arity) :=
  (List.ofFn fun i : Fin rank => List.ofFn fun j : Fin (arity i) => (⟨i,j⟩ : Var arity)).flatten

def letters : List (Symbol A arity) → ℕ
  | [] => 0
  | Sum.inl _ :: xs => 1+letters xs
  | Sum.inr _ :: xs => letters xs

def readVars : List (Symbol A arity) → List (Var arity)
  | [] => []
  | Sum.inl _ :: xs => readVars xs
  | Sum.inr v :: xs => v::readVars xs

structure Rule (A : Type*) (d : ℕ) {rank : ℕ} (arity : Fin rank → ℕ) where
  body : Fin d → List (Symbol A arity)
  positive : ∀ i, body i ≠ []
  linear : (readVars (List.ofFn body).flatten).Perm (enumerate arity)

def Symbol.render (xs : (i : Fin rank) → Tuple A (arity i)) :
    Symbol A arity → Word A
  | Sum.inl a => FreeMonoid.of a
  | Sum.inr v => (xs v.1 v.2).val

def spell (xs : (i : Fin rank) → Tuple A (arity i)) (pieces : List (Symbol A arity)) :
    Word A := (pieces.map (Symbol.render xs)).prod

@[simp] theorem spell_cons (xs : (i : Fin rank) → Tuple A (arity i))
    (p : Symbol A arity) (ps : List (Symbol A arity)) :
    spell xs (p::ps)=Symbol.render xs p * spell xs ps := rfl

private theorem piece_pos (xs : (i : Fin rank) → Tuple A (arity i)) (p : Symbol A arity) :
    0<(Symbol.render xs p).length := by
  cases p with
  | inl a => simp [Symbol.render]
  | inr v =>
    exact Nat.pos_of_ne_zero fun h => (xs v.1 v.2).property (FreeMonoid.length_eq_zero.mp h)

theorem positive_spelling (xs : (i : Fin rank) → Tuple A (arity i)) {ps : List (Symbol A arity)}
    (h : ps≠[]) : spell xs ps≠1 := by
  cases ps with
  | nil => exact (h rfl).elim
  | cons p ps =>
    intro he
    have hl := congrArg FreeMonoid.length he
    simp only [spell_cons,FreeMonoid.length_mul,FreeMonoid.length_one] at hl
    have := piece_pos xs p
    omega

def Rule.eval (r : Rule A d arity) (xs : (i : Fin rank) → Tuple A (arity i)) : Tuple A d :=
  fun i => ⟨spell xs (r.body i),positive_spelling xs (r.positive i)⟩

theorem length_spell (xs : (i : Fin rank) → Tuple A (arity i))
    (ps : List (Symbol A arity)) :
    (spell xs ps).length=letters ps+
      ((readVars ps).map fun v => (xs v.1 v.2).val.length).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [spell_cons,FreeMonoid.length_mul,Symbol.render,
      FreeMonoid.length_of,ih,letters,readVars,List.map_cons,List.sum_cons] <;> omega

theorem spell_append (xs : (i : Fin rank) → Tuple A (arity i))
    (p q : List (Symbol A arity)) : spell xs (p++q)=spell xs p*spell xs q := by
  simp only [spell,List.map_append,List.prod_append]

theorem spell_flatten (xs : (i : Fin rank) → Tuple A (arity i))
    (rows : List (List (Symbol A arity))) :
    spell xs rows.flatten=(rows.map (spell xs)).prod := by
  induction rows with
  | nil => rfl
  | cons p ps ih => simp only [List.flatten_cons,spell_append,List.map_cons,List.prod_cons,ih]

private theorem length_prod (ws : List (Word A)) :
    ws.prod.length=(ws.map FreeMonoid.length).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.prod_cons,FreeMonoid.length_mul,List.map_cons,List.sum_cons,ih]

/-- The total length of the tuple is the length obtained by spelling
the flattened row list; row boundaries contribute no letters. -/
theorem total_eval (r : Rule A d arity) (xs : (i : Fin rank) → Tuple A (arity i)) :
    TupleContext.totalLength (r.eval xs)=(spell xs (List.ofFn r.body).flatten).length := by
  simp only [TupleContext.totalLength,Rule.eval,spell_flatten,length_prod,List.map_ofFn,Function.comp_def]

private theorem map_flatten {α β : Type*} (f : α → β) (xss : List (List α)) :
    xss.flatten.map f=(xss.map (List.map f)).flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons,List.map_append,List.map_cons,ih]

private theorem sum_flatten (xss : List (List ℕ)) :
    xss.flatten.sum=(xss.map List.sum).sum := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem enumerate_weight (xs : (i : Fin rank) → Tuple A (arity i)) :
    ((enumerate arity).map fun v => (xs v.1 v.2).val.length).sum =
      (List.ofFn fun i => TupleContext.totalLength (xs i)).sum := by
  simp only [enumerate,map_flatten,sum_flatten,List.map_ofFn,Function.comp_def,
    TupleContext.totalLength]

/-- No copying or deletion: length at a parent is the letters
written by its rule plus the total lengths at its children. -/
theorem sum_rule_weight (r : Rule A d arity) (xs : (i : Fin rank) → Tuple A (arity i)) :
    TupleContext.totalLength (r.eval xs) =
      letters (List.ofFn r.body).flatten+(List.ofFn fun i => TupleContext.totalLength (xs i)).sum := by
  rw [total_eval,length_spell]
  have hp := (r.linear.map fun v => (xs v.1 v.2).val.length).sum_eq
  rw [hp,enumerate_weight]

end P13.MCFG
