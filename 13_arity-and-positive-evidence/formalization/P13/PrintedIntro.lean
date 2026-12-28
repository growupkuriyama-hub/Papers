import P13.PrintedClasses
import P13.LowerExponentialDominates

/-! The examples of the introduction and the remarks on the example grammars: the two sentences c and
acb, the grammar of {a^{2ⁿ}}, the grammar of W_n, the sizes O(n), and the elimination of empty
components in Section 2.2. -/
namespace P13.Printed

open Finset P11.FixedTyping P13.General
open P13.TupleContext hiding fill

/-! ### Derivations in Rec_s(K) -/

section Rec
variable {A S : Type*} [Semigroup S] {s : PosWord A →ₙ* S} {K : Set (List A)}

theorem rec_letter {a : A} {u v : List A} (h : u ++ [a] ++ v ∈ K) :
    Der (Rec s K) (name K 1 [[a]]) [[a]] := by
  obtain ⟨h1, h2⟩ := observed_word (by simp) h
  rw [h2]
  exact Der.node (G := Rec s K) (WRule.letter ⟨[[a]], h1⟩ a rfl) (fun _ => [])
    fun i hi => absurd hi (Nat.not_lt_zero i)

theorem rec_split {y z p q u v : List A} (hy : y ≠ []) (hz : z ≠ []) (h : u ++ (y ++ z) ++ v ∈ K)
    (hp : Der (Rec s K) (name K 1 [y]) [p]) (hq : Der (Rec s K) (name K 1 [z]) [q]) :
    Der (Rec s K) (name K 1 [y ++ z]) [p ++ q] := by
  obtain ⟨h1, h2⟩ := observed_word (by simp [hy]) h
  rw [h2]
  have := Der.node (G := Rec s K) (WRule.split ⟨[y ++ z], h1⟩ y z hy hz rfl)
    (fun i => [if i = 0 then p else q]) (two_children (by simpa using hp) (by simpa using hq))
  simpa [Rule.eval, General.spell, comp] using this

theorem rec_link {x z p : List A} {u v u' v' : List A} (hx : x ≠ []) (hz : z ≠ [])
    (h : u ++ x ++ v ∈ K) (h' : u' ++ z ++ v' ∈ K) (hs : Approx s K [x] [z])
    (hp : Der (Rec s K) (name K 1 [z]) [p]) : Der (Rec s K) (name K 1 [x]) [p] := by
  obtain ⟨h1, h2⟩ := observed_word hx h
  obtain ⟨h3, h4⟩ := observed_word hz h'
  rw [h2]
  rw [h4] at hp
  have := Der.node (G := Rec s K) (WRule.link ⟨[x], h1⟩ ⟨[z], h3⟩ hs) (fun _ => [p]) fun _ _ => hp
  simpa [Rule.eval, General.spell, comp, idRows, List.range_succ] using this

theorem rec_start {w p : List A} (hw : w ∈ K) (h0 : w ≠ [])
    (hp : Der (Rec s K) (name K 1 [w]) [p]) : p ∈ lang (Rec s K) := by
  have := Der.node (G := Rec s K) (WRule.start w hw h0) (fun _ => [p]) fun _ _ => hp
  have : Der (Rec s K) none [p] := by simpa [Rule.eval, General.spell, comp] using this
  exact this

end Rec

/-! ### The sentences c and acb -/

section TwoSentences
variable {A S : Type*} [Semigroup S]

/-- The words aⁿcbⁿ. -/
def centered (a b c : A) : Set (List A) :=
  {w | ∃ n, w = List.replicate n a ++ c :: List.replicate n b}

theorem centered_iff {a b c : A} (ha : a ≠ c) (hb : b ≠ c) {u v : List A} :
    u ++ c :: v ∈ centered a b c ↔ (∀ t ∈ u, t = a) ∧ (∀ t ∈ v, t = b) ∧ u.length = v.length := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨rfl, rfl⟩ := marked_unique (marker_not_mem ha n) (marker_not_mem hb n) h.symm
    exact ⟨fun t ht => List.eq_of_mem_replicate ht, fun t ht => List.eq_of_mem_replicate ht, by simp⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨u.length, ?_⟩
    rw [← List.eq_replicate_of_mem h1, h3, ← List.eq_replicate_of_mem h2]

theorem const_eq {b : A} {x y : List A} (hx : ∀ t ∈ x, t = b) (hy : ∀ t ∈ y, t = b)
    (h : x.length = y.length) : x = y := by
  rw [List.eq_replicate_of_mem hx, List.eq_replicate_of_mem hy, h]

theorem centered_exchange {a b c : A} (ha : a ≠ c) (hb : b ≠ c) {u v u' v' x y : List A}
    (hx : u ++ x ++ v ∈ centered a b c) (hy : u ++ y ++ v ∈ centered a b c)
    (hx' : u' ++ x ++ v' ∈ centered a b c) : u' ++ y ++ v' ∈ centered a b c := by
  have mem : ∀ {w}, w ∈ centered a b c → c ∈ w := by rintro w ⟨n, rfl⟩; simp
  by_cases hu : c ∈ u
  · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hu
    have h1 := (centered_iff (u := u₁) (v := u₂ ++ x ++ v) ha hb).mp (by simpa using hx)
    have h2 := (centered_iff (u := u₁) (v := u₂ ++ y ++ v) ha hb).mp (by simpa using hy)
    have : x = y := const_eq (fun t ht => h1.2.1 t (by simp [ht])) (fun t ht => h2.2.1 t (by simp [ht]))
      (by have := h1.2.2.symm.trans h2.2.2; simp at this; omega)
    exact this ▸ hx'
  by_cases hv : c ∈ v
  · obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem hv
    have h1 := (centered_iff (u := u ++ x ++ v₁) (v := v₂) ha hb).mp (by simpa using hx)
    have h2 := (centered_iff (u := u ++ y ++ v₁) (v := v₂) ha hb).mp (by simpa using hy)
    have : x = y := const_eq (fun t ht => h1.1 t (by simp [ht])) (fun t ht => h2.1 t (by simp [ht]))
      (by have := h1.2.2.trans h2.2.2.symm; simp at this; omega)
    exact this ▸ hx'
  have cx : c ∈ x := by have := mem hx; simp only [List.mem_append] at this; tauto
  have cy : c ∈ y := by have := mem hy; simp only [List.mem_append] at this; tauto
  obtain ⟨x₁, x₂, rfl⟩ := List.append_of_mem cx
  obtain ⟨y₁, y₂, rfl⟩ := List.append_of_mem cy
  have h1 := (centered_iff (u := u ++ x₁) (v := x₂ ++ v) ha hb).mp (by simpa using hx)
  have h2 := (centered_iff (u := u ++ y₁) (v := y₂ ++ v) ha hb).mp (by simpa using hy)
  have h3 := (centered_iff (u := u' ++ x₁) (v := x₂ ++ v') ha hb).mp (by simpa using hx')
  have h4 : (u' ++ y₁) ++ c :: (y₂ ++ v') ∈ centered a b c := by
    refine (centered_iff ha hb).mpr ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
    · rcases List.mem_append.mp ht with h | h
      · exact h3.1 t (by simp [h])
      · exact h2.1 t (by simp [h])
    · rcases List.mem_append.mp ht with h | h
      · exact h2.2.1 t (by simp [h])
      · exact h3.2.1 t (by simp [h])
    · have e1 := h1.2.2
      have e2 := h2.2.2
      have e3 := h3.2.2
      simp only [List.length_append] at *; omega
  simpa using h4

/-- {aⁿcbⁿ} is substitutable: it satisfies the one-hole condition for every typing. -/
theorem centered_one_hole (s : PosWord A →ₙ* S) {a b c : A} (ha : a ≠ c) (hb : b ≠ c) :
    centered a b c ∈ Promise s 1 := by
  intro d h0 hd
  obtain rfl : d = 1 := by omega
  intro x y hx hy _ _ ht ⟨E, hE, h1, h2⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hy
  obtain ⟨u, v, rfl⟩ := context_one hE.1
  rw [fill_word] at h1 h2
  exact word_equiv.mpr ⟨by simpa [ty, typ] using ht, fun u' v' =>
    ⟨centered_exchange ha hb h1 h2, centered_exchange ha hb h2 h1⟩⟩

/-- The introduction: the two sentences c and acb suffice to recover {aⁿcbⁿ : n ≥ 0}, whenever they
have the same type. With the trivial typing this always holds. -/
theorem two_sentences (s : PosWord A →ₙ* S) {a b c : A} (ha : a ≠ c) (hb : b ≠ c)
    (hs : ty s [[a, c, b]] = ty s [[c]]) :
    lang (Rec s {[c], [a, c, b]}) = centered a b c := by
  have k1 : [c] ∈ ({[c], [a, c, b]} : Set (List A)) := Or.inl rfl
  have k2 : [a, c, b] ∈ ({[c], [a, c, b]} : Set (List A)) := Or.inr rfl
  refine Set.Subset.antisymm (rec_sound le_rfl (centered_one_hole s ha hb) ?_).2 ?_
  · rintro w (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro w ⟨n, rfl⟩
    have key : Der (Rec s {[c], [a, c, b]}) (name _ 1 [[c]])
        [List.replicate n a ++ c :: List.replicate n b] := by
      induction n with
      | zero => exact rec_letter (u := []) (v := []) k1
      | succ n ih =>
        refine rec_link (u := []) (v := []) (u' := []) (v' := []) (by simp) (z := [a, c, b]) (by simp)
          k1 k2 ⟨hs.symm, [[], []], ?_, ?_⟩ ?_
        · exact ⟨isContext_one _ _, k1⟩
        · exact ⟨isContext_one _ _, k2⟩
        · have h1 : Der (Rec s {[c], [a, c, b]}) (name _ 1 [[a]]) [[a]] :=
            rec_letter (u := []) (v := [c, b]) k2
          have h2 : Der (Rec s {[c], [a, c, b]}) (name _ 1 [[b]]) [[b]] :=
            rec_letter (u := [a, c]) (v := []) k2
          have h3 := rec_split (u := [a]) (v := []) (by simp) (by simp) k2 ih h2
          have h4 := rec_split (u := []) (v := []) (by simp) (by simp) k2 h1 h3
          simpa [List.replicate_succ, ← List.replicate_succ'] using h4
    exact rec_start k1 (by simp) key

/-- The typing with one type. -/
def trivialTyping (A : Type*) : PosWord A →ₙ* Shorter.U1 where
  toFun _ := .one
  map_mul' _ _ := rfl

theorem clark_eyraud {a b c : A} (ha : a ≠ c) (hb : b ≠ c) :
    lang (Rec (trivialTyping A) {[c], [a, c, b]}) = centered a b c := by
  refine two_sentences _ ha hb ?_
  change [(ofHom _).ty _] = [(ofHom _).ty _]
  rw [ofHom_pos _ (ofList_ne (by simp)), ofHom_pos _ (ofList_ne (by simp))]; rfl

end TwoSentences

/-! ### Sizes -/

theorem list_sum_le {α : Type*} [DecidableEq α] (w : α → ℕ) (l : List α) :
    ∑ x ∈ l.toFinset, w x ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [insert_eq_of_mem h]; omega
    · rw [sum_insert h]; omega

/-- A list of the rules bounds the size. -/
theorem size_of_list {A N : Type*} [Fintype N] {G : Grammar A N} (l : List (N × Rule A N))
    (hl : ∀ x, x ∈ G.rules ↔ x ∈ l) {b : ℕ}
    (hb : Fintype.card N + (l.map fun x => 1 + x.2.rank + (x.2.body.flatten).length).sum ≤ b) :
    ∃ P : Finset (N × Rule A N), (∀ x, x ∈ G.rules ↔ x ∈ P) ∧ size P ≤ b := by
  classical
  refine ⟨l.toFinset, fun x => (hl x).trans List.mem_toFinset.symm, le_trans ?_ hb⟩
  exact Nat.add_le_add_left (list_sum_le _ l) _

theorem const_sum (n c : ℕ) : ((List.finRange n).map fun _ => c).sum = n * c := by simp

/-- The grammar of Section 3.2 has size O(n). -/
theorem Shorter.size_linear (n : ℕ) : ∃ P : Finset (Option (Fin (n+1)) × Rule Bool (Option (Fin (n+1)))),
    (∀ x, x ∈ (Shorter.G n).rules ↔ x ∈ P) ∧ size P ≤ 8*n + 16 := by
  refine size_of_list ([(none, ⟨0, fun _ => none, [[]]⟩),
      (none, ⟨1, fun _ => none, [[Sum.inl true, Sum.inr (0, 0)]]⟩),
      (none, ⟨1, fun _ => none, [[Sum.inl false, Sum.inr (0, 0)]]⟩),
      (none, ⟨1, fun _ => some (Fin.last n), [[Sum.inr (0, 0)]]⟩),
      (some 0, ⟨0, fun _ => none, [[Sum.inl false]]⟩)] ++
    ((List.finRange n).map fun k => (some k.succ, ⟨2, fun _ => some k.castSucc,
      [[Sum.inr (0, 0), Sum.inr (1, 0)]]⟩)) ++
    ((List.finRange n).map fun k => (some k.succ, ⟨0, fun _ => none, [[Sum.inl true]]⟩)))
    (fun ⟨X, r⟩ => ?_) ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_finRange, true_and]
    constructor
    · rintro (_ | x | _ | _ | ⟨i, j, h⟩ | ⟨i, h⟩)
      · tauto
      · cases x <;> tauto
      · tauto
      · tauto
      · have hj : j.val < n := by have := i.isLt; omega
        refine Or.inl (Or.inr ⟨⟨j, hj⟩, ?_⟩)
        have e : (⟨j, hj⟩ : Fin n).succ = i := Fin.ext (by simp [h])
        rw [e]; rfl
      · have hi : i.val - 1 < n := by have := i.isLt; omega
        refine Or.inr ⟨⟨i.val - 1, hi⟩, ?_⟩
        have e : (⟨i.val - 1, hi⟩ : Fin n).succ = i := Fin.ext (by simp; omega)
        rw [e]
    · rintro (((h | h | h | h | h) | ⟨k, h⟩) | ⟨k, h⟩)
      · rw [h]; exact R.empty
      · rw [h]; exact R.put true
      · rw [h]; exact R.put false
      · rw [h]; exact R.top
      · rw [h]; exact R.leaf
      · rw [← h]; exact R.pair _ _ (by simp)
      · rw [← h]; exact R.short _ (by simp)
  · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, Fintype.card_option,
      Fintype.card_fin]
    simp
    omega

/-- The grammar of Section 2.2 has size O(n). -/
theorem EmptyParts.size_linear (n : ℕ) :
    ∃ P : Finset (Option (Fin (n+1)) × Rule EmptyParts.L (Option (Fin (n+1)))),
      (∀ x, x ∈ (EmptyParts.G n).rules ↔ x ∈ P) ∧ size P ≤ 17*n + 9 := by
  refine size_of_list ([(some 0, ⟨0, fun _ => none, [[Sum.inl (Sum.inl .leaf)], []]⟩),
      (none, ⟨1, fun _ => some (Fin.last n), [[Sum.inr (0, 0), Sum.inl (Sum.inr true), Sum.inr (0, 1)]]⟩)] ++
    ((List.finRange n).map fun k => (some k.succ, ⟨2, fun _ => some k.castSucc,
      [[Sum.inl (Sum.inl .full), Sum.inr (0, 0), Sum.inr (1, 0), Sum.inl (Sum.inl .closeFull)],
        [Sum.inr (0, 1), Sum.inr (1, 1)]]⟩)) ++
    ((List.finRange n).map fun k => (some k.succ, ⟨1, fun _ => some k.castSucc,
      [[Sum.inl (Sum.inl .reduced), Sum.inr (0, 0), Sum.inl (Sum.inl .closeReduced)],
        [Sum.inl (Sum.inr false), Sum.inr (0, 1)]]⟩)))
    (fun ⟨X, r⟩ => ?_) ?_
  swap
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_finRange, true_and]
    constructor
    · rintro (_ | ⟨i, j, h⟩ | ⟨i, j, h⟩ | _)
      · tauto
      · have hj : j.val < n := by have := i.isLt; omega
        refine Or.inl (Or.inr ⟨⟨j, hj⟩, ?_⟩)
        have e : (⟨j, hj⟩ : Fin n).succ = i := Fin.ext (by simp [h])
        rw [e]; rfl
      · have hj : j.val < n := by have := i.isLt; omega
        refine Or.inr ⟨⟨j, hj⟩, ?_⟩
        have e : (⟨j, hj⟩ : Fin n).succ = i := Fin.ext (by simp [h])
        rw [e]; rfl
      · tauto
    · rintro (((h | h) | ⟨k, h⟩) | ⟨k, h⟩)
      · rw [h]; exact R.leaf
      · rw [h]; exact R.top
      · rw [← h]; exact R.full _ _ (by simp)
      · rw [← h]; exact R.reduced _ _ (by simp)
  · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, Fintype.card_option,
      Fintype.card_fin]
    simp
    omega

/-! ### The grammar of {a^{2ⁿ}} -/

namespace Power

/-- D₀ → a, D_i → D_{i-1}D_{i-1}. -/
inductive R (n : ℕ) : Fin (n+1) → Rule Unit (Fin (n+1)) → Prop
  | leaf : R n 0 ⟨0, fun _ => 0, [[Sum.inl ()]]⟩
  | pair (k : Fin n) : R n k.succ ⟨2, fun _ => k.castSucc, [[Sum.inr (0, 0), Sum.inr (1, 0)]]⟩

def G (n : ℕ) : Grammar Unit (Fin (n+1)) where
  fan _ := 1
  fan_pos _ := Nat.one_pos
  start := Fin.last n
  start_fan := rfl
  rules := {p | R n p.1 p.2}
  rows := by rintro X r (_ | _) <;> rfl
  bound := by
    rintro X r (_ | _) p hp <;> simp [vars] at hp
    rcases hp with rfl | rfl <;> simp
  ordered := by
    rintro X r (_ | _) i hi
    · exact absurd hi (Nat.not_lt_zero i)
    · revert i
      exact two_children (by simp [vars, List.range_succ]) (by simp [vars, List.range_succ])

theorem size_linear (n : ℕ) : ∃ P : Finset (Fin (n+1) × Rule Unit (Fin (n+1))),
    (∀ x, x ∈ (G n).rules ↔ x ∈ P) ∧ size P ≤ 6*n + 3 := by
  refine size_of_list ([(0, ⟨0, fun _ => 0, [[Sum.inl ()]]⟩)] ++
    ((List.finRange n).map fun k => (k.succ, ⟨2, fun _ => k.castSucc,
      [[Sum.inr (0, 0), Sum.inr (1, 0)]]⟩))) (fun ⟨X, r⟩ => ?_) ?_
  · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro (_ | k)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, rfl⟩
    · rintro (h | ⟨k, h⟩)
      · rw [h]; exact R.leaf
      · rw [← h]; exact R.pair k
  · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, Fintype.card_fin]
    simp
    omega

/-- The only yield of D_i is a^{2^i}. -/
theorem yields {n : ℕ} {i : Fin (n+1)} {y : Tup Unit} :
    Der (G n) i y ↔ y = [List.replicate (2^i.val) ()] := by
  constructor
  · intro h
    induction h with
    | node hr ys _ ih =>
      rcases hr with _ | k
      · rfl
      · have e0 := ih 0 Nat.zero_lt_two
        have e1 := ih 1 Nat.one_lt_two
        simp only [Rule.eval, List.map_cons, List.map_nil, General.spell, e0, e1]
        simp [comp, ← List.replicate_add, ← two_mul, pow_succ']
  · rintro rfl
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => exact Der.node (G := G n) (.leaf) (fun _ => []) fun j hj => absurd hj (Nat.not_lt_zero j)
    | succ k ih =>
      have := Der.node (G := G n) (.pair ⟨k, by omega⟩) (fun _ => [List.replicate (2^k) ()])
        fun _ _ => ih (by omega)
      simp only [Rule.eval, List.map_cons, List.map_nil, General.spell] at this
      simpa [comp, ← List.replicate_add, ← two_mul, pow_succ'] using this

theorem lang_eq (n : ℕ) : lang (G n) = {List.replicate (2^n) ()} := by
  ext w
  change Der (G n) (Fin.last n) [w] ↔ _
  rw [yields]; simp

theorem trim (n : ℕ) : Trim (G n) := by
  refine ⟨fun X => ?_, fun X => ⟨_, yields.mpr rfl⟩⟩
  have key : ∀ k, ∀ hk : k ≤ n, ∃ vs, Ctx (G n) ⟨n - k, by omega⟩ vs := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨_, .root⟩
    | succ k ih =>
      intro hk
      obtain ⟨vs, hv⟩ := ih (by omega)
      have hr := R.pair (n := n) ⟨n - (k+1), by omega⟩
      have e : (⟨n - (k+1), by omega⟩ : Fin n).succ = ⟨n - k, by omega⟩ := Fin.ext (by simp; omega)
      rw [e] at hr
      exact ⟨_, Ctx.step (G := G n) hv hr (i := 0) Nat.zero_lt_two (fun _ => _)
        fun _ _ _ => yields.mpr rfl⟩
  obtain ⟨i, hi⟩ := X
  have := key (n - i) (by omega)
  have e : (⟨n - (n - i), by omega⟩ : Fin (n+1)) = ⟨i, hi⟩ := Fin.ext (by simp only; omega)
  rwa [e] at this

/-- The rule thickness is exactly 2ⁿ. -/
theorem thickness (n t : ℕ) : ThickLE (G n) t ↔ 2^n ≤ t := by
  have hlen : ∀ w ∈ lang (G n), w.length = 2^n := by
    intro w hw; rw [lang_eq] at hw; rw [Set.mem_singleton_iff.mp hw]; simp
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨vs, ys, h1, h2, h3⟩ := h _ _ R.leaf
    rwa [hlen _ (h1.accepts (Der.node (G := G n) (.leaf) ys h2))] at h3
  · intro h
    refine ⟨(Nat.one_le_two_pow).trans h, fun X r hr => ?_⟩
    obtain ⟨vs, hv⟩ := (trim n).occurs X
    refine ⟨vs, fun i => _, hv, fun i _ => yields.mpr rfl, ?_⟩
    rwa [hlen _ (hv.accepts (Der.node hr _ fun i _ => yields.mpr rfl))]

/-- Every nonempty sample costs 2ⁿ+1. -/
theorem sample_cost {n : ℕ} {F : Finset (Word Unit)} (hF : (F : Set (Word Unit)) ⊆ words (lang (G n)))
    (hne : F.Nonempty) : MainEvidence.cost F = 2^n + 1 := by
  have h : ∀ w ∈ F, w = FreeMonoid.ofList (List.replicate (2^n) ()) := by
    intro w hw
    have h1 : w.toList ∈ lang (G n) := hF hw
    rw [lang_eq] at h1
    exact FreeMonoid.toList.injective (Set.mem_singleton_iff.mp h1)
  rw [Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, h⟩]
  unfold MainEvidence.cost
  rw [sum_singleton]
  change (List.replicate (2^n) ()).length + 1 = _
  simp

/-- No polynomial in the grammar size bounds the cost of a characteristic sample, even for languages
with one word: the cost is 2ⁿ+1, while the size is at most 6n+3. -/
theorem no_size_bound (p : ℕ → ℕ) (hp : ∃ c d, ∀ x, p x ≤ c * (x+1)^d) :
    ∃ n, ∀ P : Finset (Fin (n+1) × Rule Unit (Fin (n+1))), (∀ x, x ∈ (G n).rules ↔ x ∈ P) →
      ∀ F : Finset (Word Unit), (F : Set (Word Unit)) ⊆ words (lang (G n)) → F.Nonempty →
        p (size P) < MainEvidence.cost F := by
  obtain ⟨c, d, hp⟩ := hp
  obtain ⟨n, h0, h1⟩ := P13.Lower.exists_exponential_beats_monomial (c * 10^d) d
  have hn : c * (6*n+4)^d < 2^n := by
    rw [mul_assoc, ← mul_pow] at h1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)) h1
  refine ⟨n, fun P hP F hF hne => ?_⟩
  obtain ⟨Q, h1, h2⟩ := size_linear n
  obtain rfl : P = Q := by ext x; rw [← hP, h1]
  rw [sample_cost hF hne]
  have : c * (size P + 1)^d ≤ c * (6*n+4)^d :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  have := hp (size P)
  omega

end Power

/-! ### The grammar of W_n -/

namespace Brackets
open P13.Lower P13.Lower.SourceParser

inductive R (n : ℕ) : Fin (n+1) → Rule Source (Fin (n+1)) → Prop
  | leaf : R n 0 ⟨0, fun _ => 0, [[Sum.inl .leaf]]⟩
  | full (k : Fin n) : R n k.succ ⟨2, fun _ => k.castSucc,
      [[Sum.inl .full, Sum.inr (0, 0), Sum.inr (1, 0), Sum.inl .closeFull]]⟩
  | reduced (k : Fin n) : R n k.succ ⟨1, fun _ => k.castSucc,
      [[Sum.inl .reduced, Sum.inr (0, 0), Sum.inl .closeReduced]]⟩

/-- One nonterminal for each W_i. -/
def G (n : ℕ) : Grammar Source (Fin (n+1)) where
  fan _ := 1
  fan_pos _ := Nat.one_pos
  start := Fin.last n
  start_fan := rfl
  rules := {p | R n p.1 p.2}
  rows := by rintro X r (_ | _ | _) <;> rfl
  bound := by
    rintro X r (_ | _ | _) p hp <;> simp [vars] at hp
    · rcases hp with rfl | rfl <;> simp
    · simp [hp]
  ordered := by
    rintro X r (_ | _ | _) i hi
    · exact absurd hi (Nat.not_lt_zero i)
    · revert i
      exact two_children (by simp [vars, List.range_succ]) (by simp [vars, List.range_succ])
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp [vars, List.range_succ]

theorem size_linear (n : ℕ) : ∃ P : Finset (Fin (n+1) × Rule Source (Fin (n+1))),
    (∀ x, x ∈ (G n).rules ↔ x ∈ P) ∧ size P ≤ 13*n + 3 := by
  refine size_of_list ([(0, ⟨0, fun _ => 0, [[Sum.inl .leaf]]⟩)] ++
    ((List.finRange n).map fun k => (k.succ, ⟨2, fun _ => k.castSucc,
      [[Sum.inl .full, Sum.inr (0, 0), Sum.inr (1, 0), Sum.inl .closeFull]]⟩)) ++
    ((List.finRange n).map fun k => (k.succ, ⟨1, fun _ => k.castSucc,
      [[Sum.inl .reduced, Sum.inr (0, 0), Sum.inl .closeReduced]]⟩))) (fun ⟨X, r⟩ => ?_) ?_
  swap
  · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro (_ | k | k)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨k, rfl⟩)
      · exact Or.inr ⟨k, rfl⟩
    · rintro ((h | ⟨k, h⟩) | ⟨k, h⟩)
      · rw [h]; exact R.leaf
      · rw [← h]; exact R.full k
      · rw [← h]; exact R.reduced k
  · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, Fintype.card_fin]
    simp
    omega

theorem yields {n : ℕ} {i : Fin (n+1)} {y : Tup Source} :
    Der (G n) i y ↔ ∃ w, SrcWord i.val w ∧ y = [w] := by
  constructor
  · intro h
    induction h with
    | node hr ys _ ih =>
      rcases hr with _ | k | k
      · exact ⟨_, .leaf, rfl⟩
      · obtain ⟨u, hu, eu⟩ := ih 0 Nat.zero_lt_two
        obtain ⟨v, hv, ev⟩ := ih 1 Nat.one_lt_two
        refine ⟨_, .full hu hv, ?_⟩
        simp only [Rule.eval, List.map_cons, List.map_nil, General.spell, eu, ev]
        simp [comp]
      · obtain ⟨u, hu, eu⟩ := ih 0 Nat.one_pos
        refine ⟨_, .reduce hu, ?_⟩
        simp only [Rule.eval, List.map_cons, List.map_nil, General.spell, eu]
        simp [comp]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := i
    change SrcWord i w at hw
    induction hw with
    | leaf => exact Der.node (G := G n) (.leaf) (fun _ => []) fun j hj => absurd hj (Nat.not_lt_zero j)
    | @reduce k v _ ih =>
      have := Der.node (G := G n) (.reduced ⟨k, by omega⟩) (fun _ => [v]) fun _ _ => ih (by omega)
      simp only [Rule.eval, List.map_cons, List.map_nil, General.spell] at this
      simpa [comp] using this
    | @full k u v _ _ ihu ihv =>
      have := Der.node (G := G n) (.full ⟨k, by omega⟩) (fun i => [if i = 0 then u else v])
        (two_children (by simpa using ihu (by omega)) (by simpa using ihv (by omega)))
      simp only [Rule.eval, List.map_cons, List.map_nil, General.spell] at this
      simpa [comp] using this

theorem lang_eq (n : ℕ) : lang (G n) = {w | SrcWord n w} := by
  ext w
  change Der (G n) (Fin.last n) [w] ↔ _
  rw [yields]; simp

theorem short_word : ∀ k, ∃ w, SrcWord k w ∧ w.length = 2*k+1
  | 0 => ⟨_, .leaf, rfl⟩
  | k+1 => by
    obtain ⟨w, h1, h2⟩ := short_word k
    exact ⟨_, .reduce h1, by simp [h2]; omega⟩

theorem short_context (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n),
    ∃ vs, Ctx (G n) ⟨n - k, by omega⟩ vs ∧ total vs = 2*k
  | 0, _ => ⟨_, .root, rfl⟩
  | k+1, hk => by
    obtain ⟨vs, h1, h2⟩ := short_context n k (by omega)
    have hr := R.reduced (n := n) ⟨n - (k+1), by omega⟩
    have e : (⟨n - (k+1), by omega⟩ : Fin n).succ = ⟨n - k, by omega⟩ := Fin.ext (by simp; omega)
    rw [e] at hr
    refine ⟨_, Ctx.step (G := G n) h1 hr (i := 0) Nat.one_pos (fun _ => [])
      fun j hj h0 => absurd (Nat.lt_one_iff.mp hj) h0, ?_⟩
    rw [total_down (G := G n) hr Nat.one_pos h1.length fun j hj h0 => absurd (Nat.lt_one_iff.mp hj) h0]
    simp [letters, h2]; omega

theorem context_of (n : ℕ) (j : Fin (n+1)) : ∃ vs, Ctx (G n) j vs ∧ total vs = 2*(n - j.val) := by
  have hj := j.isLt
  have := short_context n (n - j.val) (by omega)
  have e : (⟨n - (n - j.val), by omega⟩ : Fin (n+1)) = j := Fin.ext (by simp only; omega)
  rwa [e] at this

theorem trim (n : ℕ) : Trim (G n) :=
  ⟨fun X => by obtain ⟨vs, h, _⟩ := context_of n X; exact ⟨vs, h⟩,
    fun X => by obtain ⟨w, h, _⟩ := short_word X.val; exact ⟨_, yields.mpr ⟨w, h, rfl⟩⟩⟩

/-- The rule thickness is at most 4n+1. -/
theorem thickness (n : ℕ) : ThickLE (G n) (4*n+1) := by
  refine ⟨by omega, ?_⟩
  rintro X r (_ | k | k)
  · obtain ⟨vs, h1, h2⟩ := context_of n 0
    refine ⟨vs, fun _ => [], h1, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    rw [General.length_fill (by rw [h1.length]; rfl), h2]
    simp [Rule.eval, General.spell, total]; omega
  · obtain ⟨vs, h1, h2⟩ := context_of n k.succ
    obtain ⟨w, hw, hl⟩ := short_word k.val
    have hk := k.isLt
    refine ⟨vs, fun _ => [w], h1, fun i _ => yields.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [General.length_fill (by rw [h1.length]; rfl), h2]
    simp [Rule.eval, General.spell, total, comp, hl]; omega
  · obtain ⟨vs, h1, h2⟩ := context_of n k.succ
    obtain ⟨w, hw, hl⟩ := short_word k.val
    have hk := k.isLt
    refine ⟨vs, fun _ => [w], h1, fun i _ => yields.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [General.length_fill (by rw [h1.length]; rfl), h2]
    simp [Rule.eval, General.spell, total, comp, hl]; omega

/-- W_n contains exactly one word without ⌈, and its length is 3·2ⁿ-2. -/
theorem long_word (n : ℕ) : ∃ w, w.length = 3*2^n - 2 ∧
    ∀ v, (v ∈ lang (G n) ∧ Source.reduced ∉ v) ↔ v = w := by
  refine ⟨fullWord n, fullWord_length n, fun v => ?_⟩
  rw [lang_eq]
  exact ⟨fun ⟨h1, h2⟩ => (no_reduced_iff h1).mp h2,
    by rintro rfl; exact ⟨fullWord_mem n, fullWord_no_reduced n⟩⟩

end Brackets

/-! ### Eliminating empty components, Section 2.2 -/

namespace EmptyParts
open P13.Lower P13.Lower.SourceParser

variable {S : Type*} [Semigroup S] (s : PosWord L →ₙ* S)

/-- w_n^* over the larger alphabet. -/
def star (n : ℕ) : List L := (fullWord n).map Sum.inl

theorem star_ne (n : ℕ) : star n ≠ [] := by
  cases n <;> simp [star, fullWord]

theorem pairOf_star (n : ℕ) : pairOf (fullWord n) = [star n, []] := by
  simp [pairOf, star, List.count_eq_zero.mpr (fullWord_no_reduced n)]

/-- The type of a yield of A_n with empty second component. -/
noncomputable def emptyType (n : ℕ) : List (WithOne S) := ty s [star n, []]

theorem of_type {n : ℕ} {y : Tup L} (h : Der (G n) (some (Fin.last n)) y) (ht : ty s y = emptyType s n) :
    y = [star n, []] := by
  obtain ⟨w, hw, rfl⟩ := (yields n _ y).mp h
  have h1 := mask_comp (mask_of_typ ht) 1
  have h2 : comp (pairOf w) 1 = [] := by
    rw [← List.isEmpty_iff, h1]; rfl
  rw [(second_empty hw).mp h2]; exact pairOf_star n

theorem tr_star (n : ℕ) (J : Finset ℕ) : tr J [star n, []] = [star n] := by
  have : (star n).isEmpty = false := by simpa using star_ne n
  by_cases h : 1 ∈ J <;> simp [tr, segs, h, this]

/-- The copies A_n' of A_n for an empty second component derive only w_n^*. -/
theorem copy_yields {n : ℕ} {σ : Symb (Option (Fin (n+1))) S} (h1 : σ.1 = some (Fin.last n))
    (h2 : σ.2.1 = emptyType s n) {x : Tup L} (h : Yield (PM (G n) s) σ x) : x = [star n] := by
  obtain ⟨u, h3, h4, rfl⟩ := der_of_yield h
  rw [h1] at h3
  rw [of_type s h3 (h4.trans h2), tr_star]

/-- The rule S₀ → (x₁#)(A_n') is used only for the sentence w_n^*#. -/
theorem copy_rule {n : ℕ} {τ : Symb (Option (Fin (n+1))) S} {ρ : Rule L (Symb (Option (Fin (n+1))) S)}
    (h : (τ, ρ) ∈ PM (G n) s) (h0 : τ.1 = none) {i : ℕ} (hi : i < ρ.rank)
    (h2 : (ρ.child i).2.1 = emptyType s n) {zs : ℕ → Tup L}
    (hz : ∀ j < ρ.rank, Yield (PM (G n) s) (ρ.child j) (zs j)) :
    ρ.eval zs = [star n ++ [Sum.inr true]] := by
  obtain ⟨X, r, vs, ys, hr, hv, kids, hne, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  change X = none at h0
  subst h0
  have hi : i < (kept r ys).length := hi
  have key : ∀ (m : ℕ) (hm : m < (kept r ys).length), (kept r ys)[m] < r.rank := fun m hm => (kept_lt hm).1
  have hr' : R n none r := hr
  generalize hX : (none : Option (Fin (n+1))) = X at hr'
  rcases hr' with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _
  · simp at hX
  · simp at hX
  · simp at hX
  · set r : Rule L (Option (Fin (n+1))) := ⟨1, fun _ => some (Fin.last n),
      [[Sum.inr (0, 0), Sum.inl (Sum.inr true), Sum.inr (0, 1)]]⟩
    have z0 : ∀ (m : ℕ) (hm : m < (kept r ys).length), (kept r ys)[m] = 0 := fun m hm =>
      Nat.lt_one_iff.mp (key m hm)
    rw [refine_child hi, z0 i hi] at h2
    have hy : ys 0 = [star n, []] := of_type s (kids 0 Nat.one_pos) h2
    have hz' : ∀ (m : ℕ) (hm : m < (kept r ys).length), zs m = kidTr r vs ys (kept r ys)[m] := by
      intro m hm
      have h3 := hz m hm
      rw [refine_child hm, z0 m hm] at h3
      rw [z0 m hm, kidTr_tr hr kids Nat.one_pos, hy, tr_star]
      exact copy_yields s rfl h2 h3
    rw [refine_eval hr hv.length kids hz']
    have e : r.eval ys = [star n ++ [Sum.inr true]] := by
      simp [r, Rule.eval, General.spell, hy, comp]
    rw [trace_tr (by rw [hv.length, e]; rfl), e, tr_word (by simp)]

/-- Such a rule is in P^M, for every typing. -/
theorem copy_exists (n : ℕ) : ∃ τ ρ, (τ, ρ) ∈ PM (G n) s ∧ τ.1 = none ∧
    ∃ i < ρ.rank, (ρ.child i).2.1 = emptyType s n := by
  have hd : Der (G n) (some (Fin.last n)) [star n, []] :=
    (yields n _ _).mpr ⟨fullWord n, fullWord_mem n, (pairOf_star n).symm⟩
  have hnz : NZ [star n, []] := ⟨_, by simp, star_ne n⟩
  refine ⟨_, _, ⟨none, _, _, fun _ => [star n, []], R.top, .root, fun _ _ => hd, ?_, rfl⟩, rfl, 0, ?_, ?_⟩
  · exact ⟨star n ++ [Sum.inr true], by simp [Rule.eval, General.spell, comp], by simp⟩
  · change 0 < (kept _ _).length
    simp [kept, List.range_succ, hnz]
  · rw [refine_child (by simp [kept, List.range_succ, hnz])]
    rfl

theorem copy_length (n : ℕ) : (star n ++ [Sum.inr true] : List L).length = 3*2^n - 1 := by
  have hp : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  simp [star, fullWord_length]; omega

end EmptyParts

end P13.Printed
