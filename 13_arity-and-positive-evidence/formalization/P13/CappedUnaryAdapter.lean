import P13.MCFGPureUnary

/-! The actual positive MCFG template for one step of the one-letter
private adapter used by the fixed-cap grammar transformation. -/
namespace P13.MCFG.CappedUnaryAdapter

open P11.FixedTyping
variable {A : Type*} {d : ℕ}

abbrev arity (d : ℕ) : Fin 1 → ℕ := fun _ => d

structure Edit (A : Type*) (d : ℕ) where
  component : Fin d
  letter : A
  onLeft : Bool

def slot (i : Fin d) : Var (arity d) := ⟨0,i⟩

def row (e : Edit A d) (i : Fin d) : List (Symbol A (arity d)) :=
  if i = e.component then
    if e.onLeft then [Sum.inl e.letter,Sum.inr (slot i)]
    else [Sum.inr (slot i),Sum.inl e.letter]
  else [Sum.inr (slot i)]

private theorem vars_append (xs ys : List (Symbol A (arity d))) :
    readVars (xs ++ ys) = readVars xs ++ readVars ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [readVars,ih]

private theorem vars_flatten (xs : List (List (Symbol A (arity d)))) :
    readVars xs.flatten = (xs.map readVars).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatten_cons,List.map_cons,vars_append,ih]

@[simp] theorem row_vars (e : Edit A d) (i : Fin d) : readVars (row e i) = [slot i] := by
  by_cases h : i = e.component
  · cases he : e.onLeft <;> simp [row,h,he,readVars]
  · simp [row,h,readVars]

private theorem one_var_per_row (e : Edit A d) :
    readVars (List.ofFn (row e)).flatten = List.ofFn slot := by
  have he : (readVars ∘ row e) = fun i => [slot i] := funext (row_vars e)
  rw [vars_flatten,List.map_ofFn,he]
  change (List.ofFn ((fun z => [z]) ∘ slot)).flatten = _
  rw [←List.map_ofFn]
  induction (List.ofFn (slot (d:=d))) with
  | nil => rfl
  | cons a as ih => simp [ih]

def rule (e : Edit A d) : Rule A d (arity d) where
  body := row e
  positive i := by
    intro h
    have impossible := row_vars e i
    rw [h] at impossible
    contradiction
  linear := by
    rw [one_var_per_row]
    simpa only [enumerate,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
      List.append_nil] using (List.Perm.refl (List.ofFn (slot (d:=d))))

theorem ordered (e : Edit A d) : (rule e).Ordered := by
  intro i
  have hi : i = 0 := Subsingleton.elim ..
  subst i
  have all (v : Var (arity d)) : v.1 = 0 := Subsingleton.elim ..
  change (readVars (List.ofFn (row e)).flatten).filter _ = _
  rw [one_var_per_row]
  have hx : (fun v : Var (arity d) => decide (v.1 = 0)) = fun _ => true := by
    funext v
    simp [all v]
  rw [hx,List.filter_true]
  rfl

theorem nonAdjacent (e : Edit A d) : (rule e).NonAdjacent := by
  intro i p q v w h
  exfalso
  change row e i = _ at h
  have hh := congrArg readVars h
  rw [row_vars,vars_append,vars_append] at hh
  have hl := congrArg List.length hh
  simp only [readVars,List.length_append,List.length_cons,List.length_nil] at hl
  omega

theorem eval_component (e : Edit A d) (x : Tuple A d) (i : Fin d) :
    ((rule e).eval (fun _ => x) i).val =
      if i = e.component then
        if e.onLeft then FreeMonoid.of e.letter * (x i).val
        else (x i).val * FreeMonoid.of e.letter
      else (x i).val := by
  change spell (fun _ => x) (row e i) = _
  by_cases h : i = e.component
  · cases he : e.onLeft <;> simp [row,h,he,spell,Symbol.render,slot]
  · simp [row,h,spell,Symbol.render,slot]

theorem literal_count (e : Edit A d) (i : Fin d) :
    letters (row e i) = if i = e.component then 1 else 0 := by
  by_cases h : i = e.component
  · cases he : e.onLeft <;> simp [row,h,he,letters]
  · simp [row,h,letters]

/-- An adapter node on the real parse tree preserves every component
other than its named component. -/
def shape {N : Type*} (G : Grammar A N) {X Y : N}
    (hYX : G.fan Y = G.fan X) (e : Edit A (G.fan X)) : Shape A N G.fan X where
  rank := 1
  child := fun _ => Y
  template := Eq.mp (congrArg (fun ar : Fin 1 → ℕ => Rule A (G.fan X) ar)
    (funext fun _ => hYX.symm)) (rule e)

/-- Actual tuple evaluation of a chain of single-letter rules, listed
bottom to top. -/
def replay (es : List (Edit A d)) (x : Tuple A d) : Tuple A d :=
  es.foldl (fun t e => (rule e).eval (fun _ => t)) x

def prefixAt (i : Fin d) (a : A) : Edit A d := ⟨i,a,true⟩
def suffixAt (i : Fin d) (a : A) : Edit A d := ⟨i,a,false⟩

theorem replay_append (es fs : List (Edit A d)) (x : Tuple A d) :
    replay (es ++ fs) x = replay fs (replay es x) := by
  simp [replay,List.foldl_append]

theorem prefix_chain (i : Fin d) (u : List A) (x : Tuple A d) (j : Fin d) :
    (replay (u.reverse.map (prefixAt i)) x j).val =
      if j = i then FreeMonoid.ofList u * (x j).val else (x j).val := by
  induction u with
  | nil => by_cases h : j = i <;> simp [replay,h]
  | cons a u ih =>
    rw [List.reverse_cons,List.map_append,replay_append]
    change ((rule (prefixAt i a)).eval (fun _ => replay (u.reverse.map (prefixAt i)) x) j).val = _
    rw [eval_component (prefixAt i a) (replay (u.reverse.map (prefixAt i)) x) j,ih]
    by_cases h : j = i <;> simp [prefixAt,h,mul_assoc,FreeMonoid.ofList_cons]

theorem suffix_chain (i : Fin d) (u : List A) (x : Tuple A d) (j : Fin d) :
    (replay (u.map (suffixAt i)) x j).val =
      if j = i then (x j).val * FreeMonoid.ofList u else (x j).val := by
  induction u generalizing x with
  | nil => by_cases h : j = i <;> simp [replay,h]
  | cons a u ih =>
    change (replay (u.map (suffixAt i)) ((rule (suffixAt i a)).eval (fun _ => x)) j).val = _
    rw [ih,eval_component]
    by_cases h : j = i <;> simp [suffixAt,h,mul_assoc,FreeMonoid.ofList_cons]

end P13.MCFG.CappedUnaryAdapter
