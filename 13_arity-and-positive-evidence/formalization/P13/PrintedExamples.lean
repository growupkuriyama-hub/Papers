import P13.PrintedWitness
import P13.SecondHolePrice
import P13.LowerFiveSource

/-! Examples of the running text: the marked palindromes and copies of Proposition 8.2 and of the
table in Section 1.2, the grammar of Section 2.2 whose empty components cannot be eliminated
cheaply, and the grammar of Section 3.2 whose representatives are shorter than its yields. -/
namespace P13.Printed

open P11.FixedTyping P13.General
open P13.TupleContext hiding fill

/-! ### Marked palindromes and copies -/

section Marked
variable {A S : Type*} [Semigroup S]

/-- All words w#wᴿ where w does not contain #. -/
def palindromes (c : A) : Set (List A) := {w | ∃ u : List A, c ∉ u ∧ w = u ++ c :: u.reverse}

/-- All words w#w where w does not contain #. -/
def copies (c : A) : Set (List A) := {w | ∃ u : List A, c ∉ u ∧ w = u ++ c :: u}

theorem marked_unique {c : A} {u v u' v' : List A} (hu : c ∉ u) (hv : c ∉ v)
    (h : u ++ c :: v = u' ++ c :: v') : u' = u ∧ v' = v := by
  have := (List.append_cons_inj_of_not_mem hu hv).mp h
  exact ⟨this.1.symm, this.2.2.symm⟩

theorem power_word (a : A) (k : ℕ) : (FreeMonoid.of a ^ k).toList = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, FreeMonoid.toList_mul, ih, List.replicate_succ']; rfl

/-- Proposition 8.2(a): the words of L in a⁺#a⁺ are exactly the words aⁿ#aⁿ, n ≥ 1. -/
theorem marked_no_typing [Finite S] (s : PosWord A →ₙ* S) {a c : A}
    {L : Set (List A)} (hL : ∀ m n : ℕ,
      List.replicate (m+1) a ++ c :: List.replicate (n+1) a ∈ L ↔ m = n) :
    L ∉ Sub s 2 := by
  rw [sub_iff (by omega)]
  refine SecondHole.no_typing s (a := a) (c := c) _ fun m n => ?_
  have hw : (FreeMonoid.of a ^ (m+1) * FreeMonoid.of c * FreeMonoid.of a ^ (n+1)).toList =
      List.replicate (m+1) a ++ c :: List.replicate (n+1) a := by
    simp only [FreeMonoid.toList_mul, power_word, FreeMonoid.toList_of]; simp
  change (FreeMonoid.of a ^ (m+1) * FreeMonoid.of c * FreeMonoid.of a ^ (n+1)).toList ∈ L ↔ _
  rw [hw, hL]

theorem marker_not_mem {a c : A} (hac : a ≠ c) (n : ℕ) : c ∉ List.replicate n a :=
  fun h => hac (List.eq_of_mem_replicate h).symm

/-- Proposition 8.2(a) for w#wᴿ. -/
theorem palindromes_no_typing [Finite S] (s : PosWord A →ₙ* S) {a c : A} (hac : a ≠ c) :
    palindromes c ∉ Sub s 2 := by
  refine marked_no_typing s (a := a) (c := c) fun m n => ⟨?_, ?_⟩
  · rintro ⟨u, _, h⟩
    obtain ⟨h1, h2⟩ := marked_unique (marker_not_mem hac (m+1)) (marker_not_mem hac (n+1)) h
    have e1 := congrArg List.length h1
    have e2 := congrArg List.length h2
    simp at e1 e2; omega
  · rintro rfl
    exact ⟨_, marker_not_mem hac (m+1), by simp⟩

/-- Proposition 8.2(a) for w#w. -/
theorem copies_no_typing [Finite S] (s : PosWord A →ₙ* S) {a c : A} (hac : a ≠ c) :
    copies c ∉ Sub s 2 := by
  refine marked_no_typing s (a := a) (c := c) fun m n => ⟨?_, ?_⟩
  · rintro ⟨u, _, h⟩
    obtain ⟨h1, h2⟩ := marked_unique (marker_not_mem hac (m+1)) (marker_not_mem hac (n+1)) h
    have e1 := congrArg List.length h1
    have e2 := congrArg List.length h2
    simp at e1 e2; omega
  · rintro rfl
    exact ⟨_, marker_not_mem hac (m+1), rfl⟩

theorem palindrome_iff {c : A} {u v : List A} :
    u ++ c :: v ∈ palindromes c ↔ (c ∉ u ∧ v = u.reverse) ∨ ∃ w, c ∉ w ∧ u ≠ w ∧
      u ++ c :: v = w ++ c :: w.reverse := by
  constructor
  · rintro ⟨w, hw, h⟩
    by_cases e : u = w
    · subst e
      exact Or.inl ⟨hw, (List.cons.inj (List.append_cancel_left h)).2⟩
    · exact Or.inr ⟨w, hw, e, h⟩
  · rintro (⟨h1, rfl⟩ | ⟨w, h1, _, h2⟩)
    · exact ⟨u, h1, rfl⟩
    · exact ⟨w, h1, h2⟩

theorem palindrome_split {c : A} {u v : List A} (h : u ++ c :: v ∈ palindromes c) :
    c ∉ u ∧ v = u.reverse := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨h1, h2⟩ := marked_unique hw (by simpa using hw) h.symm
  exact ⟨by rw [h1]; exact hw, by rw [h2, h1]⟩

theorem palindrome_exchange {c : A} {u v u' v' x y : List A} (hx : u ++ x ++ v ∈ palindromes c)
    (hy : u ++ y ++ v ∈ palindromes c) (hx' : u' ++ x ++ v' ∈ palindromes c) :
    u' ++ y ++ v' ∈ palindromes c := by
  have hc : c ∈ u ++ x ++ v := by obtain ⟨w, _, h⟩ := hx; rw [h]; simp
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hc
      have h1 := (palindrome_split (u := u₁) (v := u₂ ++ x ++ v) (by simpa using hx)).2
      have h2 := (palindrome_split (u := u₁) (v := u₂ ++ y ++ v) (by simpa using hy)).2
      have : x = y := by simpa using h1.trans h2.symm
      exact this ▸ hx'
    · by_cases hcy : c ∈ y
      · obtain ⟨x₁, x₂, rfl⟩ := List.append_of_mem hc
        obtain ⟨y₁, y₂, rfl⟩ := List.append_of_mem hcy
        obtain ⟨_, h1⟩ := palindrome_split (u := u ++ x₁) (v := x₂ ++ v) (by simpa using hx)
        obtain ⟨n2, h2⟩ := palindrome_split (u := u ++ y₁) (v := y₂ ++ v) (by simpa using hy)
        obtain ⟨n3, h3⟩ := palindrome_split (u := u' ++ x₁) (v := x₂ ++ v') (by simpa using hx')
        rw [List.reverse_append] at h1 h2 h3
        have key : y₂ ++ v' = y₁.reverse ++ u'.reverse := by
          rcases List.append_eq_append_iff.mp h1 with ⟨z, e1, e2⟩ | ⟨z, e1, e2⟩
          · -- x₁ᴿ = x₂ z and v = z uᴿ
            rw [e1, List.append_assoc] at h3
            have h3 := List.append_cancel_left h3
            rw [e2, ← List.append_assoc] at h2
            have h2 := List.append_cancel_right h2
            rw [h3, ← h2]; simp
          · -- x₂ = x₁ᴿ z and uᴿ = z v
            rw [e1, List.append_assoc] at h3
            have h3 := List.append_cancel_left h3
            rw [e2, ← List.append_assoc] at h2
            have h2 := List.append_cancel_right h2
            rw [h2, ← h3]; simp
        refine ⟨u' ++ y₁, ?_, by simp [key]⟩
        intro h
        rcases List.mem_append.mp h with h | h
        · exact n3 (List.mem_append_left _ h)
        · exact n2 (List.mem_append_right _ h)
      · -- the marker of the second word lies in u or v, and x = y
        have hcu : c ∈ u ++ y ++ v := by obtain ⟨w, _, h⟩ := hy; rw [h]; simp
        rcases List.mem_append.mp hcu with h | h
        · rcases List.mem_append.mp h with h | h
          · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem h
            have h1 := (palindrome_split (u := u₁) (v := u₂ ++ x ++ v) (by simpa using hx)).2
            have h2 := (palindrome_split (u := u₁) (v := u₂ ++ y ++ v) (by simpa using hy)).2
            have : x = y := by simpa using h1.trans h2.symm
            exact this ▸ hx'
          · exact (hcy h).elim
        · obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem h
          have h1 := (palindrome_split (u := u ++ x ++ v₁) (v := v₂) (by simpa using hx)).2
          have h2 := (palindrome_split (u := u ++ y ++ v₁) (v := v₂) (by simpa using hy)).2
          have : x = y := by simpa using List.reverse_injective (h1.symm.trans h2)
          exact this ▸ hx'
  · obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem hc
    have h1 := (palindrome_split (u := u ++ x ++ v₁) (v := v₂) (by simpa using hx)).2
    have h2 := (palindrome_split (u := u ++ y ++ v₁) (v := v₂) (by simpa using hy)).2
    have : x = y := by simpa using List.reverse_injective (h1.symm.trans h2)
    exact this ▸ hx'

/-- The table of Section 1.2: w#wᴿ satisfies the one-hole condition, even untyped. -/
theorem palindromes_one_hole (s : PosWord A →ₙ* S) (c : A) : palindromes c ∈ Promise s 1 := by
  intro d h0 hd
  obtain rfl : d = 1 := by omega
  intro x y hx hy _ _ ht ⟨E, hE, h1, h2⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hy
  obtain ⟨u, v, rfl⟩ := context_one hE.1
  rw [fill_word] at h1 h2
  exact word_equiv.mpr ⟨by simpa [ty, typ] using ht, fun u' v' =>
    ⟨palindrome_exchange h1 h2, palindrome_exchange h2 h1⟩⟩

/-- All words w#wᴿ with w over the letters in Γ. -/
def palindromesOver (Γ : Set A) (c : A) : Set (List A) :=
  {w | ∃ u : List A, (∀ a ∈ u, a ∈ Γ) ∧ w = u ++ c :: u.reverse}

theorem palindromesOver_eq {Γ : Set A} {c : A} (hc : c ∉ Γ) :
    palindromesOver Γ c = palindromes c ∩ {w | ∀ a ∈ w, a = c ∨ a ∈ Γ} := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, fun h => hc (hu c h), rfl⟩, fun a ha => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.mem_reverse] at ha
    rcases ha with h | h | h
    · exact Or.inr (hu a h)
    · exact Or.inl h
    · exact Or.inr (hu a h)
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨u, fun a ha => (h a (by simp [ha])).resolve_left fun e => hu (e ▸ ha), rfl⟩

/-- Proposition 8.2(b): for every set Γ of letters without #, the words w#wᴿ with w over Γ
satisfy the one-hole condition for every typing. For Γ = {a} these are the words aⁿ#aⁿ. -/
theorem palindromesOver_one_hole (s : PosWord A →ₙ* S) {Γ : Set A} {c : A} (hc : c ∉ Γ) :
    palindromesOver Γ c ∈ Promise s 1 := by
  rw [palindromesOver_eq hc]
  intro d h0 hd
  obtain rfl : d = 1 := by omega
  intro x y hx hy _ _ ht ⟨E, hE, h1, h2⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hy
  obtain ⟨u, v, rfl⟩ := context_one hE.1
  rw [fill_word] at h1 h2
  have key : ∀ {x y u' v' : List A}, u ++ x ++ v ∈ palindromes c → u ++ y ++ v ∈ palindromes c →
      (∀ a ∈ u ++ y ++ v, a = c ∨ a ∈ Γ) →
      u' ++ x ++ v' ∈ palindromes c ∩ {w | ∀ a ∈ w, a = c ∨ a ∈ Γ} →
      u' ++ y ++ v' ∈ palindromes c ∩ {w | ∀ a ∈ w, a = c ∨ a ∈ Γ} := by
    intro x y u' v' p1 p2 p3 ⟨p4, p5⟩
    refine ⟨palindrome_exchange p1 p2 p4, fun a ha => ?_⟩
    have p5 : ∀ a ∈ u' ++ x ++ v', a = c ∨ a ∈ Γ := p5
    simp only [List.mem_append] at ha p3 p5
    rcases ha with (h | h) | h
    · exact p5 a (Or.inl (Or.inl h))
    · exact p3 a (Or.inl (Or.inr h))
    · exact p5 a (Or.inr h)
  exact word_equiv.mpr ⟨by simpa [ty, typ] using ht, fun u' v' =>
    ⟨key h1.1 h2.1 h2.2, key h2.1 h1.1 h1.2⟩⟩

end Marked

/-! ### Rules of rank at most two -/

theorem two_children {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) : ∀ i < 2, P i := by
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> assumption

/-! ### Representatives that are not yields, Section 3.2 -/

namespace Shorter

/-- The semilattice U₁ = {1, ζ}. -/
inductive U1 where
  | one | zeta
  deriving DecidableEq

instance : Semigroup U1 where
  mul := fun | .one, y => y | .zeta, _ => .zeta
  mul_assoc := by rintro (_ | _) (_ | _) (_ | _) <;> rfl

/-- The letters a = false and b = true. -/
def mark (w : List Bool) : U1 := if true ∈ w then .zeta else .one

theorem mark_append (u v : List Bool) : mark (u ++ v) = mark u * mark v := by
  by_cases hu : true ∈ u <;> by_cases hv : true ∈ v <;> simp [mark, hu, hv] <;> rfl

/-- The type records whether a word contains b. -/
def s : PosWord Bool →ₙ* U1 where
  toFun x := mark x.val.toList
  map_mul' x y := mark_append x.val.toList y.val.toList

theorem ty_word {w : List Bool} (h : w ≠ []) : ty s [w] = [((mark w : U1) : WithOne U1)] := by
  change [(ofHom s).ty w] = _
  rw [ofHom_pos s (ofList_ne h)]; rfl

/-- S₀ → λ | aS₀ | bS₀ | D_n, D₀ → a, D_i → D_{i-1}D_{i-1} | b. -/
inductive R (n : ℕ) : Option (Fin (n+1)) → Rule Bool (Option (Fin (n+1))) → Prop
  | empty : R n none ⟨0, fun _ => none, [[]]⟩
  | put (x : Bool) : R n none ⟨1, fun _ => none, [[Sum.inl x, Sum.inr (0, 0)]]⟩
  | top : R n none ⟨1, fun _ => some (Fin.last n), [[Sum.inr (0, 0)]]⟩
  | leaf : R n (some 0) ⟨0, fun _ => none, [[Sum.inl false]]⟩
  | pair (i j : Fin (n+1)) (h : i.val = j.val+1) :
      R n (some i) ⟨2, fun _ => some j, [[Sum.inr (0, 0), Sum.inr (1, 0)]]⟩
  | short (i : Fin (n+1)) (h : 0 < i.val) : R n (some i) ⟨0, fun _ => none, [[Sum.inl true]]⟩

def G (n : ℕ) : Grammar Bool (Option (Fin (n+1))) where
  fan _ := 1
  fan_pos _ := Nat.one_pos
  start := none
  start_fan := rfl
  rules := {p | R n p.1 p.2}
  rows := by rintro X r (_ | _ | _ | _ | _ | _) <;> rfl
  bound := by
    rintro X r (_ | _ | _ | _ | _ | _) p hp <;> simp [vars] at hp
    · simp [hp]
    · simp [hp]
    · rcases hp with rfl | rfl <;> simp
  ordered := by
    rintro X r (_ | _ | _ | _ | _ | _) i hi
    · exact absurd hi (Nat.not_lt_zero i)
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp [vars, List.range_succ]
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp [vars, List.range_succ]
    · exact absurd hi (Nat.not_lt_zero i)
    · revert i
      exact two_children (by simp [vars, List.range_succ]) (by simp [vars, List.range_succ])
    · exact absurd hi (Nat.not_lt_zero i)

/-- The grammar generates all words. -/
theorem all_words (n : ℕ) : lang (G n) = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  change Der (G n) none [w]
  induction w with
  | nil =>
    have := Der.node (G := G n) (.empty) (fun _ => []) fun i hi => absurd hi (Nat.not_lt_zero i)
    simpa [Rule.eval, spell] using this
  | cons x w ih =>
    have := Der.node (G := G n) (.put x) (fun _ => [w]) fun i _ => ih
    simpa [Rule.eval, spell, comp] using this

theorem pair_yield {n : ℕ} {i j : Fin (n+1)} (h : i.val = j.val+1) {u v : List Bool}
    (hu : Der (G n) (some j) [u]) (hv : Der (G n) (some j) [v]) :
    Der (G n) (some i) [u ++ v] := by
  have := Der.node (G := G n) (.pair i j h) (fun k => [if k = 0 then u else v])
    (two_children (by simpa using hu) (by simpa using hv))
  simpa [Rule.eval, spell, comp] using this

/-- a^{2^i} is a yield of D_i. -/
theorem long_yield (n : ℕ) : ∀ (k : ℕ) (hk : k < n+1),
    Der (G n) (some ⟨k, hk⟩) [List.replicate (2^k) false]
  | 0, hk => by
    have := Der.node (G := G n) (.leaf) (fun _ => []) fun i hi => absurd hi (Nat.not_lt_zero i)
    simpa [Rule.eval, spell] using this
  | k+1, hk => by
    have ih := long_yield n k (by omega)
    have := pair_yield (i := ⟨k+1, hk⟩) (j := ⟨k, by omega⟩) rfl ih ih
    rwa [← List.replicate_add, ← two_mul, ← pow_succ'] at this

/-- It is the only yield of D_i without b. -/
theorem only_yield {n : ℕ} {X : Option (Fin (n+1))} {y : Tup Bool} (h : Der (G n) X y) :
    ∀ i, X = some i → ∃ w, w ≠ [] ∧ y = [w] ∧ (true ∉ w → w = List.replicate (2^i.val) false) := by
  induction h with
  | @node X r hr ys _ ih =>
    intro i hi
    rcases hr with _ | x | _ | _ | ⟨i', j, h⟩ | ⟨i', h⟩
    · simp at hi
    · simp at hi
    · simp at hi
    · obtain rfl := Option.some.inj hi
      exact ⟨[false], by simp, by simp [Rule.eval, spell], fun _ => rfl⟩
    · obtain rfl := Option.some.inj hi
      obtain ⟨u, u0, hu, hu'⟩ := ih 0 Nat.zero_lt_two j rfl
      obtain ⟨v, v0, hv, hv'⟩ := ih 1 Nat.one_lt_two j rfl
      refine ⟨u ++ v, by simp [u0], by simp [Rule.eval, spell, hu, hv, comp], fun hn => ?_⟩
      have h1 : true ∉ u := fun h => hn (by simp [h])
      have h2 : true ∉ v := fun h => hn (by simp [h])
      rw [hu' h1, hv' h2, ← List.replicate_add, h, ← two_mul, ← pow_succ']
    · obtain rfl := Option.some.inj hi
      exact ⟨[true], by simp, by simp [Rule.eval, spell], fun hn => (hn (by simp)).elim⟩

/-- The symbol D_n^1. -/
def sym (n : ℕ) : Symb (Option (Fin (n+1))) U1 :=
  (some (Fin.last n), [((U1.one : U1) : WithOne U1)], ∅)

theorem mark_long (k : ℕ) : mark (List.replicate k false) = .one := by
  have : true ∉ List.replicate k false := fun h => by simpa using List.eq_of_mem_replicate h
  simp [mark, this]

theorem sym_mem (n : ℕ) : sym n ∈ VM (G n) s := by
  have hne : List.replicate (2^n) false ≠ [] := by simp
  have hr : (none, ⟨1, fun _ => some (Fin.last n), [[Sum.inr (0, 0)]]⟩) ∈ (G n).rules := R.top
  have hc := Ctx.step (G := G n) .root hr (i := 0) Nat.one_pos (fun _ => [])
    fun j hj h0 => absurd (Nat.lt_one_iff.mp hj) h0
  refine ⟨_, [List.replicate (2^n) false], hc, long_yield n n (by omega), ?_, _,
    List.mem_singleton_self _, hne⟩
  simp only [symAt, sym, Prod.mk.injEq, true_and]
  refine ⟨by rw [ty_word hne, mark_long], ?_⟩
  simp [gaps]

/-- Every yield of D_n^1 has length 2ⁿ. -/
theorem yield_length {n : ℕ} {x : Tup Bool} (h : Yield (PM (G n) s) (sym n) x) :
    x = [List.replicate (2^n) false] := by
  obtain ⟨u, h1, h2, h3⟩ := der_of_yield h
  obtain ⟨w, h0, rfl, hw⟩ := only_yield h1 _ rfl
  rw [ty_word h0] at h2
  have hn : true ∉ w := by
    intro hm
    have : mark w = .zeta := by simp [mark, hm]
    rw [this] at h2
    have := WithOne.coe_inj.mp (List.cons.inj h2).1
    cases this
  rw [h3, tr_word h0, hw hn]; rfl

/-- The representative of D_n^1 is a. -/
theorem representative (n : ℕ) : omega (G n) s (sym n) = [[false]] := by
  have hy : Yield (PM (G n) s) (sym n) [List.replicate (2^n) false] := by
    obtain ⟨x, hx⟩ := yield_exists (sym_mem n)
    rwa [← yield_length hx]
  have key : ∀ x : List Bool, x ≠ [] → true ∉ x →
      Equiv s (lang (G n)) [x] [List.replicate (2^n) false] := by
    intro x h0 hx
    rw [all_words]
    refine ⟨by rw [ty_word h0, ty_word (by simp), mark_long]; simp [mark, hx], ?_⟩
    ext E; simp [dist]
  refine (omega_spec (sym_mem n)).unique ⟨⟨_, hy, key [false] (by simp) (by simp)⟩, ?_⟩
  rintro x ⟨y, h1, h2⟩
  rw [yield_length h1] at h2
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (typ_len h2.1)
  have h0 : x ≠ [] := by
    rintro rfl
    exact absurd (empty_class h2.symm) (by simp)
  obtain ⟨c, x, rfl⟩ := List.exists_cons_of_ne_nil h0
  cases x with
  | nil =>
    right
    cases c with
    | false => exact ⟨rfl, le_rfl⟩
    | true =>
      have := h2.1
      rw [ty_word h0, ty_word (by simp), mark_long] at this
      have := WithOne.coe_inj.mp (List.cons.inj this).1
      cases this
  | cons d x => left; simp [total]

end Shorter

/-! ### Empty components, Section 2.2 -/

namespace EmptyParts

open P13.Lower P13.Lower.SourceParser

/-- The five letters of W_n, and b = inr false, # = inr true. -/
abbrev L := Source ⊕ Bool

inductive R (n : ℕ) : Option (Fin (n+1)) → Rule L (Option (Fin (n+1))) → Prop
  | leaf : R n (some 0) ⟨0, fun _ => none, [[Sum.inl (Sum.inl .leaf)], []]⟩
  | full (i j : Fin (n+1)) (h : i.val = j.val+1) : R n (some i) ⟨2, fun _ => some j,
      [[Sum.inl (Sum.inl .full), Sum.inr (0, 0), Sum.inr (1, 0), Sum.inl (Sum.inl .closeFull)],
        [Sum.inr (0, 1), Sum.inr (1, 1)]]⟩
  | reduced (i j : Fin (n+1)) (h : i.val = j.val+1) : R n (some i) ⟨1, fun _ => some j,
      [[Sum.inl (Sum.inl .reduced), Sum.inr (0, 0), Sum.inl (Sum.inl .closeReduced)],
        [Sum.inl (Sum.inr false), Sum.inr (0, 1)]]⟩
  | top : R n none ⟨1, fun _ => some (Fin.last n),
      [[Sum.inr (0, 0), Sum.inl (Sum.inr true), Sum.inr (0, 1)]]⟩

/-- The grammar of Section 2.2. -/
def G (n : ℕ) : Grammar L (Option (Fin (n+1))) where
  fan X := if X = none then 1 else 2
  fan_pos X := by split_ifs <;> decide
  start := none
  start_fan := rfl
  rules := {p | R n p.1 p.2}
  rows := by rintro X r (_ | _ | _ | _) <;> rfl
  bound := by
    rintro X r (_ | _ | _ | _) p hp <;> simp [vars] at hp
    · rcases hp with rfl | rfl | rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
  ordered := by
    rintro X r (_ | _ | _ | _) i hi
    · exact absurd hi (Nat.not_lt_zero i)
    · revert i
      exact two_children (by simp [vars, List.range_succ]) (by simp [vars, List.range_succ])
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp [vars, List.range_succ]
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp [vars, List.range_succ]

/-- (w, b^{|w|_⌈}). -/
def pairOf (w : List Source) : Tup L :=
  [w.map Sum.inl, List.replicate (w.count .reduced) (Sum.inr false)]

theorem pairOf_full (u v : List Source) : pairOf ([.full] ++ u ++ v ++ [.closeFull]) =
    [Sum.inl .full :: (u.map Sum.inl ++ (v.map Sum.inl ++ [Sum.inl .closeFull])),
      List.replicate (u.count .reduced + v.count .reduced) (Sum.inr false)] := by
  have : ([.full] ++ u ++ v ++ [.closeFull] : List Source).count .reduced =
      u.count .reduced + v.count .reduced := by simp [List.count_append]
  rw [pairOf, this]; simp

theorem yields_sub {n : ℕ} {X : Option (Fin (n+1))} {y : Tup L} (h : Der (G n) X y) :
    ∀ i, X = some i → ∃ w, SrcWord i.val w ∧ y = pairOf w := by
  induction h with
  | @node X r hr ys _ ih =>
    intro i hi
    rcases hr with _ | ⟨i', j, h⟩ | ⟨i', j, h⟩ | _
    · obtain rfl := Option.some.inj hi
      exact ⟨_, .leaf, by simp [Rule.eval, spell, pairOf]⟩
    · obtain rfl := Option.some.inj hi
      obtain ⟨u, hu, eu⟩ := ih 0 Nat.zero_lt_two j rfl
      obtain ⟨v, hv, ev⟩ := ih 1 Nat.one_lt_two j rfl
      refine ⟨_, h ▸ SrcWord.full hu hv, ?_⟩
      rw [pairOf_full]
      simp [Rule.eval, spell, eu, ev, pairOf, comp]
      exact (List.replicate_add _ _ _).symm
    · obtain rfl := Option.some.inj hi
      obtain ⟨u, hu, eu⟩ := ih 0 Nat.one_pos j rfl
      refine ⟨_, h ▸ SrcWord.reduce hu, ?_⟩
      simp [Rule.eval, spell, eu, pairOf, comp, List.count_append, List.replicate_succ]
    · simp at hi

theorem yields_sup {n k : ℕ} {w : List Source} (h : SrcWord k w) :
    ∀ hk : k < n+1, Der (G n) (some ⟨k, hk⟩) (pairOf w) := by
  induction h with
  | leaf =>
    intro hk
    have := Der.node (G := G n) (.leaf) (fun _ => []) fun i hi => absurd hi (Nat.not_lt_zero i)
    simpa [Rule.eval, spell, pairOf] using this
  | @reduce k v _ ih =>
    intro hk
    have := Der.node (G := G n) (.reduced ⟨k+1, hk⟩ ⟨k, by omega⟩ rfl) (fun _ => pairOf v)
      fun i _ => ih _
    simpa [Rule.eval, spell, pairOf, comp, List.count_append, List.replicate_succ] using this
  | @full k u v _ _ ihu ihv =>
    intro hk
    have := Der.node (G := G n) (.full ⟨k+1, hk⟩ ⟨k, by omega⟩ rfl)
      (fun i => if i = 0 then pairOf u else pairOf v)
      (two_children (by simpa using ihu _) (by simpa using ihv _))
    rw [pairOf_full]
    simp [Rule.eval, spell, pairOf, comp] at this ⊢
    rw [List.replicate_add]; exact this

/-- L_G(A_i) = {(w, b^{|w|_⌈}) : w ∈ W_i}. -/
theorem yields (n : ℕ) (i : Fin (n+1)) (y : Tup L) :
    Der (G n) (some i) y ↔ ∃ w, SrcWord i.val w ∧ y = pairOf w :=
  ⟨fun h => yields_sub h i rfl, by rintro ⟨w, h, rfl⟩; exact yields_sup h i.isLt⟩

/-- The second component is empty only for the word w_i^*. -/
theorem second_empty {i : ℕ} {w : List Source} (h : SrcWord i w) :
    comp (pairOf w) 1 = [] ↔ w = fullWord i := by
  rw [← no_reduced_iff h]
  simp [pairOf, comp, List.count_eq_zero]

/-- The language {w#b^{|w|_⌈} : w ∈ W_n}. -/
theorem language (n : ℕ) : lang (G n) = {v | ∃ w, SrcWord n w ∧
    v = w.map Sum.inl ++ Sum.inr true :: List.replicate (w.count .reduced) (Sum.inr false)} := by
  ext v
  constructor
  · intro h
    have h : Der (G n) none [v] := h
    generalize hX : (none : Option (Fin (n+1))) = X at h
    generalize hy : [v] = y at h
    cases h with
    | node hr ys kids =>
      rcases hr with _ | ⟨i, j, h⟩ | ⟨i, j, h⟩ | _
      · simp at hX
      · simp at hX
      · simp at hX
      · obtain ⟨w, hw, e⟩ := yields_sub (kids 0 Nat.one_pos) (Fin.last n) rfl
        exact ⟨w, hw, by simpa [Rule.eval, spell, e, pairOf, comp] using hy⟩
  · rintro ⟨w, hw, rfl⟩
    have := Der.node (G := G n) (.top) (fun _ => pairOf w) fun i _ => yields_sup hw (by omega)
    simpa [Rule.eval, spell, pairOf, comp] using this

/-- The only sentence whose second component is empty is w_n^*#, of length 3·2ⁿ-1. -/
theorem long_sentence {n : ℕ} {w : List Source} (h : SrcWord n w)
    (h0 : comp (pairOf w) 1 = []) :
    (w.map Sum.inl ++ [Sum.inr true] : List L).length = 3*2^n - 1 := by
  rw [(second_empty h).mp h0]
  have hp : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  simp [fullWord_length]; omega

end EmptyParts

end P13.Printed
