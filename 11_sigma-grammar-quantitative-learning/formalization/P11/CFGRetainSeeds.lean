import P11.CFGDenseSentinels

/-! Remove unchosen occurrences from an existing antichain without
changing the original parse or the chosen replacement derivations. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A B : Type*} {G : BinaryCFG N A} {X : N}

def filterAt (f : ℕ → Bool) : List B → ℕ → List B
  | [], _ => []
  | x::xs, i => if f i then x :: filterAt f xs (i+1) else filterAt f xs (i+1)

theorem filterAt_append (f : ℕ → Bool) (l r : List B) (i : ℕ) :
    filterAt f (l++r) i = filterAt f l i ++ filterAt f r (i+l.length) := by
  induction l generalizing i with
  | nil => simp [filterAt]
  | cons x xs ih =>
    have he : i+1+xs.length=i+(xs.length+1) := by omega
    cases h : f i <;> simp [filterAt,h,ih,he,List.cons_append]

theorem filterAt_empty (f : ℕ → Bool) (l : List B) (i : ℕ)
    (h : ∀ j, i ≤ j → j < i+l.length → f j = false) : filterAt f l i = [] := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    have hi := h i (le_refl i) (by omega)
    simp only [filterAt,hi,Bool.false_eq_true,↓reduceIte]
    exact ih (i+1) (fun j h₁ h₂ => h j (by omega) (by omega))

/-- From the literal order of an antichain, select exactly two
specified occurrences, even if their seed words happen to coincide. -/
theorem filterAt_pair (pre mid post : List B) (x y : B) :
    let f := fun j => decide (j=pre.length ∨ j=pre.length+1+mid.length)
    filterAt f (pre ++ [x] ++ mid ++ [y] ++ post) 0 = [x,y] := by
  dsimp only
  let f := fun j => decide (j=pre.length ∨ j=pre.length+1+mid.length)
  change filterAt f (pre ++ [x] ++ mid ++ [y] ++ post) 0 = _
  rw [show pre ++ [x] ++ mid ++ [y] ++ post =
      pre ++ ([x] ++ (mid ++ ([y] ++ post))) by simp only [List.append_assoc]]
  simp only [filterAt_append,List.length_singleton,Nat.zero_add]
  have hpre : filterAt f pre 0 = [] := filterAt_empty _ _ _ (by
    intro j hj h
    exact decide_eq_false (by omega))
  have hmid : filterAt f mid (pre.length+1) = [] := filterAt_empty _ _ _ (by
    intro j hj h
    exact decide_eq_false (by omega))
  have hpost : filterAt f post (pre.length+1+mid.length+1) = [] := filterAt_empty _ _ _ (by
    intro j h _
    exact decide_eq_false (by omega))
  have hx : f pre.length = true := decide_eq_true (Or.inl rfl)
  have hy : f (pre.length+1+mid.length) = true := decide_eq_true (Or.inr rfl)
  simp only [hpre,hmid,hpost,filterAt,hx,hy,↓reduceIte,List.nil_append,List.cons_append]

namespace Mark

def keepAt (f : ℕ → Bool) : {X : N} → {p : Parse G X} → Mark G p → ℕ → Option (Mark G p)
  | _, _, .atRoot p z, i => if f i then some (.atRoot p z) else none
  | _, _, .unit m, i => (keepAt f m i).map .unit
  | _, _, .left m, i => (keepAt f m i).map .left
  | _, _, .right m, i => (keepAt f m i).map .right
  | _, _, .both m n, i =>
    match keepAt f m i, keepAt f n (i+m.selected.length) with
    | none, none => none
    | some u, none => some (.left u)
    | none, some v => some (.right v)
    | some u, some v => some (.both u v)

theorem selected_keepAt {p : Parse G X} (m : Mark G p) (f : ℕ → Bool) (i : ℕ) :
    ((m.keepAt f i).map selected).getD [] = filterAt f m.selected i := by
  induction m generalizing i with
  | atRoot p z =>
    cases h : f i <;> simp [keepAt,selected,filterAt,h]
  | unit m ih =>
    cases h : keepAt f m i <;> simpa [keepAt,selected,h] using ih i
  | left m ih =>
    cases h : keepAt f m i <;> simpa [keepAt,selected,h] using ih i
  | right m ih =>
    cases h : keepAt f m i <;> simpa [keepAt,selected,h] using ih i
  | both m n ih₁ ih₂ =>
    cases h₁ : keepAt f m i <;> cases h₂ : keepAt f n (i+m.selected.length) <;>
      simpa [keepAt,selected,h₁,h₂,filterAt_append] using
        congrArg₂ List.append (ih₁ i) (ih₂ (i+m.selected.length))

theorem retain_pair {p : Parse G X} (m : Mark G p)
    {pre mid post : List (Slot G)} {x y : Slot G}
    (h : m.selected = pre ++ [x] ++ mid ++ [y] ++ post) :
    ∃ m' : Mark G p, m'.selected = [x,y] := by
  let f := fun j => decide (j=pre.length ∨ j=pre.length+1+mid.length)
  have hh := m.selected_keepAt f 0
  rw [h,filterAt_pair pre mid post x y] at hh
  cases he : m.keepAt f 0 with
  | none => simp [he] at hh
  | some m' => exact ⟨m',by simpa only [he,Option.map_some,Option.getD_some] using hh⟩

end Mark

end P11.FixedTyping.BinaryCFG
