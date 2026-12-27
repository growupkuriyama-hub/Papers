import P13.GeneralGrammar
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-! Section 5.2 for arbitrary MCFGs, the part about words. Components of a
subtree may be empty, before and after a reset.

Copies of a power are collected inside the component that contains them.
A component without movable copies contributes no hole. So the comparison uses
at most as many holes as the subtree has components. -/
namespace P13.General

open Finset

variable {A T : Type*} [Monoid T]

/-- A typing of nonempty words, extended by a fresh identity for the empty word. -/
structure Typing (A T : Type*) [Monoid T] where
  ty : List A → T
  nil : ty [] = 1
  app : ∀ u v, ty (u ++ v) = ty u * ty v
  one : ∀ u, ty u = 1 → u = []

/-- The inner words of a context are nonempty. -/
def Inner (v : Tup A) : Prop := ∀ x ∈ v.tail.dropLast, x ≠ []

/-- Substitutability at d holes, Definition 2.1(c). -/
def SubD (τ : Typing A T) (L : Set (List A)) (d : ℕ) : Prop :=
  ∀ x y : Tup A, x.length = d →
    List.Forall₂ (fun a b => a ≠ [] ∧ b ≠ [] ∧ τ.ty a = τ.ty b) x y →
    ∀ v w : Tup A, v.length = d+1 → w.length = d+1 → Inner v → Inner w →
      fill v x ∈ L → fill v y ∈ L → fill w x ∈ L → fill w y ∈ L

/-- The two words may be exchanged in every surrounding. -/
def WEq (L : Set (List A)) (u v : List A) : Prop := ∀ a b, a ++ u ++ b ∈ L ↔ a ++ v ++ b ∈ L

variable {τ : Typing A T} {L : Set (List A)}

theorem WEq.refl (u : List A) : WEq L u u := fun _ _ => Iff.rfl

theorem WEq.trans {u v w : List A} (h : WEq L u v) (h' : WEq L v w) : WEq L u w :=
  fun a b => (h a b).trans (h' a b)

theorem WEq.app {u u' v v' : List A} (h : WEq L u u') (h' : WEq L v v') :
    WEq L (u ++ v) (u' ++ v') := by
  intro a b
  have h1 := h a (v ++ b)
  have h2 := h' (a ++ u') b
  simp only [List.append_assoc] at h1 h2 ⊢
  exact h1.trans h2

/-! ### Powers -/

def rep (w : List A) (n : ℕ) : List A := (List.replicate n w).flatten

@[simp] theorem rep_zero (w : List A) : rep w 0 = [] := rfl

theorem rep_succ (w : List A) (n : ℕ) : rep w (n+1) = w ++ rep w n := by
  simp [rep, List.replicate_succ]

theorem rep_add (w : List A) (m n : ℕ) : rep w (m+n) = rep w m ++ rep w n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, rep_succ, ih, rep_succ, List.append_assoc]

theorem rep_succ' (w : List A) (n : ℕ) : rep w (n+1) = rep w n ++ w := by
  rw [rep_add]; simp [rep_succ]

theorem rep_length (w : List A) (n : ℕ) : (rep w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [rep_succ, List.length_append, ih]; ring

theorem rep_type {w : List A} (h : τ.ty w * τ.ty w = τ.ty w) (n : ℕ) : τ.ty (rep w (n+1)) = τ.ty w := by
  induction n with
  | zero => simp [rep_succ]
  | succ n ih => rw [rep_succ, τ.app, ih, h]

/-- The exchange (move) of copies of a word of idempotent type. -/
def Moves (L : Set (List A)) (w : List A) : Prop :=
  ∀ z, z ≠ [] → WEq L (w ++ z ++ (w ++ w)) (w ++ w ++ z ++ w)

theorem moves_of_power (h2 : SubD τ L 2) {w : List A} (hw : w ≠ []) (hi : τ.ty w * τ.ty w = τ.ty w)
    {a b : List A} (hL : a ++ rep w 4 ++ b ∈ L) : Moves L w := by
  have hww : w ++ w ≠ [] := by simp [hw]
  have ht : τ.ty (w ++ w) = τ.ty w := by rw [τ.app, hi]
  have e1 : fill [a, w, b] [w, w ++ w] ∈ L := by
    simpa [fill, rep, List.replicate_succ] using hL
  have e2 : fill [a, w, b] [w ++ w, w] ∈ L := by
    simpa [fill, rep, List.replicate_succ] using hL
  intro z hz p q
  have i1 : Inner [a, w, b] := by intro x hx; simp at hx; exact hx ▸ hw
  have i2 : Inner [p, z, q] := by intro x hx; simp at hx; exact hx ▸ hz
  constructor
  · intro h
    have := h2 [w, w ++ w] [w ++ w, w] rfl
      (.cons ⟨hw, hww, ht.symm⟩ (.cons ⟨hww, hw, ht⟩ .nil)) _ [p, z, q] rfl rfl i1 i2 e1 e2
      (by simpa [fill] using h)
    simpa [fill] using this
  · intro h
    have := h2 [w ++ w, w] [w, w ++ w] rfl
      (.cons ⟨hww, hw, ht⟩ (.cons ⟨hw, hww, ht.symm⟩ .nil)) _ [p, z, q] rfl rfl i1 i2 e2 e1
      (by simpa [fill] using h)
    simpa [fill] using this

theorem moves_many {w : List A} (hM : Moves L w) {z : List A} (hz : z ≠ []) (n : ℕ) :
    ∀ e, WEq L (rep w (e+1) ++ z ++ (rep w n ++ w)) (rep w (e+1+n) ++ z ++ w) := by
  induction n with
  | zero => intro e; simpa using WEq.refl _
  | succ n ih =>
    intro e
    have h := ((WEq.refl (L := L) (rep w e)).app (hM z hz)).app (WEq.refl (rep w n))
    have hc : rep w n ++ w = w ++ rep w n := by rw [← rep_succ', rep_succ]
    have e1 : rep w e ++ (w ++ z ++ (w ++ w)) ++ rep w n =
        rep w (e+1) ++ z ++ (rep w (n+1) ++ w) := by
      rw [rep_succ' w e, rep_succ w n]
      simp only [List.append_assoc, hc]
    have e2 : rep w e ++ (w ++ w ++ z ++ w) ++ rep w n =
        rep w (e+1+1) ++ z ++ (rep w n ++ w) := by
      rw [rep_succ' w (e+1), rep_succ' w e, hc]
      simp only [List.append_assoc]
    rw [e1, e2] at h
    have := h.trans (ih (e+1))
    rwa [show e+1+1+n = e+1+(n+1) by omega] at this

/-! ### Factors of a power -/

def FacOf (w y : List A) : Prop := ∃ n p q, p ++ y ++ q = rep w n

theorem FacOf.left {w u v : List A} (h : FacOf w (u ++ v)) : FacOf w u := by
  obtain ⟨n, p, q, h⟩ := h
  exact ⟨n, p, v ++ q, by simpa using h⟩

theorem FacOf.right {w u v : List A} (h : FacOf w (u ++ v)) : FacOf w v := by
  obtain ⟨n, p, q, h⟩ := h
  exact ⟨n, p ++ u, q, by simpa using h⟩

theorem prefix_power {w : List A} (n : ℕ) : ∀ {y q : List A}, y ++ q = rep w n →
    ∃ k b, y = rep w k ++ b ∧ b.length ≤ w.length := by
  induction n with
  | zero =>
    intro y q h
    have : y = [] := by simp at h; exact h.1
    exact ⟨0, [], by simp [this], by simp⟩
  | succ n ih =>
    intro y q h
    rw [rep_succ] at h
    rcases List.append_eq_append_iff.mp h with ⟨c, h1, _⟩ | ⟨c, h1, h2⟩
    · exact ⟨0, y, by simp, by rw [h1]; simp⟩
    · obtain ⟨k, b, hk, hb⟩ := ih h2.symm
      exact ⟨k+1, b, by rw [h1, hk, rep_succ]; simp, hb⟩

theorem FacOf.split {w y : List A} (h : FacOf w y) :
    ∃ a k b, y = a ++ rep w k ++ b ∧ a.length ≤ w.length ∧ b.length ≤ w.length := by
  obtain ⟨n, p, q, h⟩ := h
  induction n generalizing p with
  | zero =>
    have : y = [] := by simp at h; exact h.2.1
    exact ⟨[], 0, [], by simp [this], by simp, by simp⟩
  | succ n ih =>
    rw [rep_succ, List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · rcases List.append_eq_append_iff.mp h2 with ⟨d, h3, _⟩ | ⟨d, h3, h4⟩
      · refine ⟨y, 0, [], by simp, ?_, by simp⟩
        rw [h1, h3]; simp; omega
      · obtain ⟨k, b, hk, hb⟩ := prefix_power n h4.symm
        exact ⟨c, k, b, by rw [h3, hk]; simp, by rw [h1]; simp, hb⟩
    · exact ih c (by rw [h2]; simp)

/-! ### Replacing factors -/

/-- z arises from y by replacing k disjoint factors by words of total length β. -/
inductive Ed : ℕ → ℕ → List A → List A → Prop
  | same (u : List A) : Ed 0 0 u u
  | cons (u c x : List A) {k β : ℕ} {y z : List A} (h : Ed k β y z) :
      Ed (k+1) (β + x.length) (u ++ c ++ y) (u ++ x ++ z)

theorem Ed.pre {k β : ℕ} {y z : List A} (h : Ed k β y z) (u : List A) :
    Ed k β (u ++ y) (u ++ z) := by
  cases h with
  | same v => exact .same _
  | cons v c x h => simpa using Ed.cons (u ++ v) c x h

theorem Ed.app {k β k' β' : ℕ} {y z y' z' : List A} (h : Ed k β y z) (h' : Ed k' β' y' z') :
    Ed (k+k') (β+β') (y ++ y') (z ++ z') := by
  induction h with
  | same u => simpa using h'.pre u
  | @cons u c x k β y z h ih =>
    have := Ed.cons u c x ih
    rw [show k+1+k' = k+k'+1 by omega, show β + x.length + β' = β + β' + x.length by omega]
    simpa using this

theorem Ed.whole (y x : List A) : Ed 1 x.length y x := by
  simpa using Ed.cons [] y x (Ed.same [])

/-- The normal form of a word inside which copies of w have been collected. -/
structure Coll (L : Set (List A)) (w : List A) (z : List A) (budget room : ℕ) where
  l : List A
  e : ℕ
  r : List A
  eqv : WEq L z (l ++ rep w e ++ r)
  len : z.length = l.length + e * w.length + r.length
  short : l.length + r.length ≤ budget
  head : 0 < e → ∃ r', r = w ++ r'
  tail : e = 0 → r = []
  fits : 0 < e → (e+3) * w.length ≤ room

theorem coll_piece {w u : List A} (h : FacOf w u) :
    Nonempty (Coll L w u (5 * w.length) u.length) := by
  obtain ⟨a, k, b, rfl, ha, hb⟩ := h.split
  by_cases hk : 4 ≤ k
  · obtain ⟨e, rfl⟩ : ∃ e, k = e+3 := ⟨k-3, by omega⟩
    have he : a ++ rep w (e+3) ++ b = a ++ rep w e ++ (rep w 3 ++ b) := by rw [rep_add]; simp
    refine ⟨⟨a, e, rep w 3 ++ b, he ▸ WEq.refl _, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp only [List.length_append, rep_length]; ring
    · simp only [List.length_append, rep_length]; omega
    · intro _; exact ⟨rep w 2 ++ b, by rw [rep_succ]; simp⟩
    · intro h; omega
    · intro _; simp only [List.length_append, rep_length]; omega
  · refine ⟨⟨a ++ rep w k ++ b, 0, [], by simpa using WEq.refl _, by simp, ?_, by simp,
      fun _ => rfl, by simp⟩⟩
    have : k * w.length ≤ 3 * w.length := Nat.mul_le_mul_right _ (by omega)
    simp only [List.length_append, rep_length, List.length_nil]
    omega

theorem coll_short (w x : List A) : Nonempty (Coll L w x x.length 0) :=
  ⟨⟨x, 0, [], by simpa using WEq.refl _, by simp, by simp, by simp, fun _ => rfl, by simp⟩⟩

theorem coll_append {w z z' : List A} (hw : w ≠ []) {b b' m m' : ℕ}
    (hM : 6 * w.length ≤ m + m' → Moves L w)
    (c : Coll L w z b m) (c' : Coll L w z' b' m') :
    Nonempty (Coll L w (z ++ z') (b + b') (m + m')) := by
  have hs := c.short
  have hs' := c'.short
  have hl := c.len
  have hl' := c'.len
  have hE := c.eqv.app c'.eqv
  rcases Nat.eq_zero_or_pos c.e with h0 | h0
  · refine ⟨⟨c.l ++ c'.l, c'.e, c'.r, ?_, ?_, ?_, c'.head, c'.tail, fun h => ?_⟩⟩
    · rw [h0, c.tail h0] at hE; simpa using hE
    · rw [h0, c.tail h0] at hl; simp at hl ⊢; omega
    · simp; omega
    · exact (c'.fits h).trans (Nat.le_add_left _ _)
  · rcases Nat.eq_zero_or_pos c'.e with h1 | h1
    · refine ⟨⟨c.l, c.e, c.r ++ c'.l, ?_, ?_, ?_, fun h => ?_, fun h => by omega, fun h => ?_⟩⟩
      · rw [h1, c'.tail h1] at hE; simpa using hE
      · rw [h1, c'.tail h1] at hl'; simp at hl' ⊢; omega
      · simp; omega
      · obtain ⟨r', hr⟩ := c.head h
        exact ⟨r' ++ c'.l, by rw [hr]; simp⟩
      · exact (c.fits h).trans (Nat.le_add_right _ _)
    · obtain ⟨r, hr⟩ := c.head h0
      obtain ⟨r', hr'⟩ := c'.head h1
      have f := c.fits h0
      have f' := c'.fits h1
      have hw' : 0 < w.length := List.length_pos_iff.mpr hw
      have hsum : (c.e + c'.e + 6) * w.length ≤ m + m' := by
        have : (c.e + c'.e + 6) * w.length = (c.e+3)*w.length + (c'.e+3)*w.length := by ring
        omega
      have hM := hM (le_trans (Nat.mul_le_mul_right _ (by omega)) hsum)
      obtain ⟨e, he⟩ : ∃ e, c.e = e+1 := ⟨c.e-1, by omega⟩
      have hz : c.r ++ c'.l ≠ [] := by rw [hr]; simp [hw]
      have hm := ((WEq.refl (L := L) c.l).app (moves_many hM hz c'.e e)).app (WEq.refl r')
      refine ⟨⟨c.l, c.e + c'.e, c.r ++ c'.l ++ c'.r, ?_, ?_, ?_, fun _ => ?_, fun h => by omega,
        fun _ => ?_⟩⟩
      · refine hE.trans ?_
        rw [hr', he]
        simpa using hm
      · simp only [List.length_append, hl, hl']; ring
      · simp only [List.length_append]; omega
      · exact ⟨r ++ c'.l ++ c'.r, by rw [hr]; simp⟩
      · exact le_trans (Nat.mul_le_mul_right _ (by omega)) hsum

/-- Collecting the copies of w in a word that arose from a factor of a power of w. -/
theorem coll_edit {w : List A} (hw : w ≠ []) {k β : ℕ} {y z : List A} (h : Ed k β y z)
    (hf : FacOf w y) (hM : 6 * w.length ≤ y.length → Moves L w) :
    Nonempty (Coll L w z (5 * w.length * (k+1) + β) y.length) := by
  induction h with
  | same u => simpa using coll_piece (L := L) hf
  | @cons u c x k β y z h ih =>
    have hlen : (u ++ c ++ y).length = u.length + c.length + y.length := by
      simp only [List.length_append]
    obtain ⟨c₁⟩ := coll_piece (L := L) hf.left.left
    obtain ⟨c₂⟩ := coll_short (L := L) w x
    obtain ⟨c₃⟩ := ih hf.right fun h => hM (by omega)
    obtain ⟨d⟩ := coll_append hw (fun h => hM (by omega)) c₁ c₂
    obtain ⟨d⟩ := coll_append hw (fun h => hM (by omega)) d c₃
    refine ⟨⟨d.l, d.e, d.r, d.eqv, d.len, ?_, d.head, d.tail, fun h => (d.fits h).trans (by omega)⟩⟩
    have := d.short
    have e : 5 * w.length * (k+1+1) = 5 * w.length + 5 * w.length * (k+1) := by ring
    omega

/-! ### Turning the collected powers into holes -/

abbrev Item (A : Type*) := List A × List A × Bool

/-- The words around the flagged holes, when the current word is v. -/
def ctxOf : List A → Tup A → List (Item A) → Tup A
  | v, v' :: vs, (p, r, true) :: it => (v ++ p) :: ctxOf (r ++ v') vs it
  | v, v' :: vs, (p, r, false) :: it => ctxOf (v ++ p ++ r ++ v') vs it
  | v, _, _ => [v]

def pick : List (Item A) → Tup A → Tup A
  | (_, _, true) :: it, e :: es => e :: pick it es
  | (_, _, false) :: it, _ :: es => pick it es
  | _, _ => []

def full : List (Item A) → Tup A → Tup A
  | (p, r, _) :: it, e :: es => (p ++ e ++ r) :: full it es
  | _, _ => []

theorem fill_append_head (u v : List A) (vs y : Tup A) :
    fill ((u ++ v) :: vs) y = u ++ fill (v :: vs) y := by cases y <;> simp [fill]

/-- Unflagged items carry the empty word. -/
def Quiet : List (Item A) → Tup A → Prop
  | (_, _, b) :: it, e :: es => (b = false → e = []) ∧ Quiet it es
  | _, _ => True

theorem fill_full : ∀ (it : List (Item A)) (vs es : Tup A) (v : List A), vs.length = it.length →
    es.length = it.length → Quiet it es →
    fill (v :: vs) (full it es) = fill (ctxOf v vs it) (pick it es)
  | [], vs, es, v, h, h', _ => by
    obtain rfl : vs = [] := by simpa using h
    obtain rfl : es = [] := by simpa using h'
    rfl
  | (p, r, b) :: it, v' :: vs, e :: es, v, h, h', hq => by
    have ih := fill_full it vs es
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h h'
    cases b with
    | true =>
      have := ih (r ++ v') h h' hq.2
      simp only [full, ctxOf, pick, fill, ← this, fill_append_head]
      simp
    | false =>
      have := ih (v ++ p ++ r ++ v') h h' hq.2
      simp only [full, ctxOf, pick, ← this, fill, hq.1 rfl, fill_append_head]
      simp
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h', _ => by simp at h'

theorem ctxOf_length : ∀ (it : List (Item A)) (vs es : Tup A) (v : List A), vs.length = it.length →
    es.length = it.length → (ctxOf v vs it).length = (pick it es).length + 1
  | [], vs, es, v, h, h' => by
    obtain rfl : vs = [] := by simpa using h
    rfl
  | (p, r, b) :: it, v' :: vs, e :: es, v, h, h' => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h h'
    cases b with
    | true => simp [ctxOf, pick, ctxOf_length it vs es _ h h']
    | false => simp [ctxOf, pick, ctxOf_length it vs es _ h h']
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h' => by simp at h'

theorem ctxOf_inner : ∀ (it : List (Item A)) (vs : Tup A) (v : List A),
    (∀ x ∈ it, x.2.2 = true → x.2.1 ≠ []) →
    ∃ h t, ctxOf v vs it = h :: t ∧ (v ≠ [] → h ≠ []) ∧ ∀ x ∈ t, x ≠ []
  | [], vs, v, _ => ⟨v, [], by cases vs <;> rfl, id, by simp⟩
  | (p, r, b) :: it, [], v, _ => ⟨v, [], rfl, id, by simp⟩
  | (p, r, b) :: it, v' :: vs, v, hR => by
    cases b with
    | true =>
      obtain ⟨h, t, he, h1, h2⟩ := ctxOf_inner it vs (r ++ v') fun x hx => hR x (by simp [hx])
      have hr : r ≠ [] := hR (p, r, true) (by simp) rfl
      refine ⟨v ++ p, h :: t, by simp [ctxOf, he], fun hv => by simp [hv], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1 (by simp [hr])
      · exact h2 x hx
    | false =>
      obtain ⟨h, t, he, h1, h2⟩ := ctxOf_inner it vs (v ++ p ++ r ++ v')
        fun x hx => hR x (by simp [hx])
      exact ⟨h, t, he, fun hv => h1 (by simp [hv]), h2⟩

theorem inner_ctxOf {it : List (Item A)} (h : ∀ x ∈ it, x.2.2 = true → x.2.1 ≠ []) (vs : Tup A)
    (v : List A) : Inner (ctxOf v vs it) := by
  obtain ⟨a, t, he, _, h2⟩ := ctxOf_inner it vs v h
  intro x hx
  rw [he] at hx
  exact h2 x (List.dropLast_subset _ hx)

theorem total_pick : ∀ (it : List (Item A)) (es : Tup A), es.length = it.length → Quiet it es →
    total (pick it es) = total es
  | [], es, h, _ => by
    obtain rfl : es = [] := by simpa using h
    rfl
  | (p, r, b) :: it, e :: es, h, hq => by
    have ih := total_pick it es (by simpa using h) hq.2
    cases b with
    | true => simpa [pick, total] using ih
    | false => simpa [pick, total, hq.1 rfl] using ih
  | _ :: _, [], h, _ => by simp at h

/-- The flags alone decide which holes are kept. -/
theorem pick_flags : ∀ (it it' : List (Item A)) (es : Tup A),
    it.map (fun x => x.2.2) = it'.map (fun x => x.2.2) → pick it es = pick it' es
  | [], [], _, _ => rfl
  | (p, r, b) :: it, (p', r', b') :: it', es, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases es with
    | nil => cases b <;> rfl
    | cons e es => cases b <;> simp [pick, pick_flags it it' es h]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem fill_weq : ∀ {x y : Tup A}, List.Forall₂ (WEq L) x y → ∀ (vs : Tup A) (a : List A),
    a ++ fill vs x ∈ L ↔ a ++ fill vs y ∈ L
  | _, _, .nil, _, _ => Iff.rfl
  | _, _, .cons h hs, [], _ => by simp [fill]
  | x :: xs, y :: ys, .cons h hs, v :: vs, a => by
    have h1 := h (a ++ v) (fill vs xs)
    have h2 := fill_weq hs vs (a ++ v ++ y)
    simp only [fill, List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2

theorem total_map (d : ℕ) (g : ℕ → List A) :
    total ((List.range d).map g) = ∑ j ∈ range d, (g j).length := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ, List.map_append, Finset.sum_range_succ, ← ih]
    simp [total]

theorem full_map (d : ℕ) (P R : ℕ → List A) (b : ℕ → Bool) (E : ℕ → List A) :
    full ((List.range d).map fun j => (P j, R j, b j)) ((List.range d).map E) =
      (List.range d).map fun j => P j ++ E j ++ R j := by
  induction List.range d with
  | nil => rfl
  | cons a l ih => simp [full, ih]

theorem quiet_map (l : List ℕ) (P R : ℕ → List A) (b : ℕ → Bool) (E : ℕ → List A)
    (h : ∀ j ∈ l, b j = false → E j = []) : Quiet (l.map fun j => (P j, R j, b j)) (l.map E) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h a (by simp), ih fun j hj => h j (by simp [hj])⟩

theorem pick_forall (l : List ℕ) (P R : ℕ → List A) (b : ℕ → Bool) (E E' : ℕ → List A)
    {Rel : List A → List A → Prop} (h : ∀ j ∈ l, b j = true → Rel (E j) (E' j)) :
    List.Forall₂ Rel (pick (l.map fun j => (P j, R j, b j)) (l.map E))
      (pick (l.map fun j => (P j, R j, b j)) (l.map E')) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have ih := ih fun j hj => h j (by simp [hj])
    have h0 := h a (by simp)
    cases hb : b a with
    | true => simpa [pick, hb] using ⟨h0 hb, ih⟩
    | false => simpa [pick, hb] using ih

theorem pick_length_le : ∀ (it : List (Item A)) (es : Tup A), (pick it es).length ≤ es.length
  | (_, _, true) :: it, e :: es => by simpa [pick] using pick_length_le it es
  | (_, _, false) :: it, _ :: es => by
    simpa [pick] using (pick_length_le it es).trans (Nat.le_succ _)
  | [], es => by cases es <;> simp [pick]
  | _ :: _, [] => by simp [pick]

/-- Lemma 5.4. Fix the words around a subtree with d components, and let each
component of its yield y be a factor of a power of a word w_j of idempotent type.
Suppose that y is no longer than any tuple with the same types that is accepted
there. Two accepted tuples whose collected forms have equivalent
residues have the same total length. The second residue shows whether copies were
collected. -/
theorem records_determine {d h : ℕ} (hd : d ≤ h) (hS : ∀ k, 0 < k → k ≤ h → SubD τ L k)
    {v : List A} {vs : Tup A} (hv : vs.length = d) (y w : ℕ → List A)
    (hw : ∀ j < d, w j ≠ []) (hi : ∀ j < d, τ.ty (w j) * τ.ty (w j) = τ.ty (w j))
    (hy : fill (v :: vs) ((List.range d).map y) ∈ L) (hF : ∀ j < d, FacOf (w j) (y j))
    (hmin : ∀ y' : ℕ → List A, (∀ j < d, τ.ty (y' j) = τ.ty (y j)) →
      fill (v :: vs) ((List.range d).map y') ∈ L →
      ∑ j ∈ range d, (y j).length ≤ ∑ j ∈ range d, (y' j).length)
    (P R : ℕ → List A) {z z' : ℕ → List A} {b : ℕ → ℕ}
    (hz : fill (v :: vs) ((List.range d).map z) ∈ L)
    (hz' : fill (v :: vs) ((List.range d).map z') ∈ L)
    (c : ∀ j, Coll L (w j) (z j) (b j) (y j).length)
    (c' : ∀ j, Coll L (w j) (z' j) (b j) (y j).length)
    (rP : ∀ j < d, WEq L (c j).l (P j) ∧ (c j).l.length = (P j).length)
    (rP' : ∀ j < d, WEq L (c' j).l (P j) ∧ (c' j).l.length = (P j).length)
    (rR : ∀ j < d, WEq L (c j).r (R j) ∧ (c j).r.length = (R j).length)
    (rR' : ∀ j < d, WEq L (c' j).r (R j) ∧ (c' j).r.length = (R j).length) :
    ∑ j ∈ range d, (z j).length = ∑ j ∈ range d, (z' j).length := by
  classical
  -- the second residue is empty exactly when nothing was collected
  have flag : ∀ j < d, (0 < (c j).e ↔ 0 < (c' j).e) := by
    have key : ∀ j < d, ∀ {x : List A} (C : Coll L (w j) x (b j) (y j).length),
        (0 < C.e ↔ 0 < C.r.length) := by
      intro j hj x C
      constructor
      · intro h
        obtain ⟨r', hr⟩ := C.head h
        have := List.length_pos_iff.mpr (hw j hj)
        rw [hr, List.length_append]; omega
      · intro h
        by_contra h0
        rw [C.tail (by omega)] at h
        simp at h
    intro j hj
    rw [key j hj (c j), key j hj (c' j), (rR j hj).2, (rR' j hj).2]
  -- one direction for the powers alone
  have key : ∀ (z z' : ℕ → List A)
      (_ : fill (v :: vs) ((List.range d).map z) ∈ L)
      (_ : fill (v :: vs) ((List.range d).map z') ∈ L)
      (c : ∀ j, Coll L (w j) (z j) (b j) (y j).length)
      (c' : ∀ j, Coll L (w j) (z' j) (b j) (y j).length)
      (_ : ∀ j < d, (0 < (c j).e ↔ 0 < (c' j).e))
      (_ : ∀ j < d, WEq L (c j).l (P j) ∧ (c j).l.length = (P j).length)
      (_ : ∀ j < d, WEq L (c' j).l (P j) ∧ (c' j).l.length = (P j).length)
      (_ : ∀ j < d, WEq L (c j).r (R j) ∧ (c j).r.length = (R j).length)
      (_ : ∀ j < d, WEq L (c' j).r (R j) ∧ (c' j).r.length = (R j).length),
      ∑ j ∈ range d, (rep (w j) (c j).e).length ≤ ∑ j ∈ range d, (rep (w j) (c' j).e).length := by
    intro z z' hz hz' c c' flag rP rP' rR rR'
    let F : ℕ → Bool := fun j => decide (0 < (c j).e)
    -- the yield y contains the collected power in each flagged component
    have hdec : ∀ j, ∃ a r, j < d → y j = a ++ rep (w j) (c j).e ++ r ∧ (F j = true → r ≠ []) := by
      intro j
      by_cases hj : j < d
      · by_cases he : 0 < (c j).e
        · obtain ⟨a, k, q, hk, ha, hq⟩ := (hF j hj).split
          have hf := (c j).fits he
          have hwl : 0 < (w j).length := List.length_pos_iff.mpr (hw j hj)
          have hl : (y j).length = a.length + k * (w j).length + q.length := by
            rw [hk]; simp only [List.length_append, rep_length]
          have hke : (c j).e + 1 ≤ k := by
            have h1 : ((c j).e + 1) * (w j).length ≤ k * (w j).length := by
              have : ((c j).e+3) * (w j).length =
                ((c j).e+1) * (w j).length + 2 * (w j).length := by ring
              omega
            exact Nat.le_of_mul_le_mul_right h1 hwl
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hke
          refine ⟨a, w j ++ rep (w j) m ++ q, fun _ => ⟨?_, fun _ => by simp [hw j hj]⟩⟩
          refine hk.trans ?_
          rw [hm, rep_add, rep_succ']
          simp only [List.append_assoc]
        · refine ⟨y j, [], fun _ => ⟨?_, fun h => absurd (of_decide_eq_true h) he⟩⟩
          rw [Nat.le_zero.mp (Nat.not_lt.mp he)]; simp
      · exact ⟨[], [], fun h => (hj h).elim⟩
    choose a r har using hdec
    let E : ℕ → List A := fun j => rep (w j) (c j).e
    let E' : ℕ → List A := fun j => rep (w j) (c' j).e
    let itY := (List.range d).map fun j => (a j, r j, F j)
    let itR := (List.range d).map fun j => (P j, R j, F j)
    have hq : ∀ j ∈ List.range d, F j = false → E j = [] := by
      intro j _ h
      have : (c j).e = 0 := by simpa [F] using h
      simp [E, this]
    have hq' : ∀ j ∈ List.range d, F j = false → E' j = [] := by
      intro j hj h
      have h0 : ¬ 0 < (c j).e := of_decide_eq_false h
      have : (c' j).e = 0 := by
        have := mt (flag j (List.mem_range.mp hj)).mpr h0
        omega
      simp [E', this]
    have lenY : itY.length = d := by simp [itY]
    have lenR : itR.length = d := by simp [itR]
    -- the words with the residues in place
    have hres : ∀ (z : ℕ → List A) (c : ∀ j, Coll L (w j) (z j) (b j) (y j).length),
        fill (v :: vs) ((List.range d).map z) ∈ L →
        (∀ j < d, WEq L (c j).l (P j) ∧ (c j).l.length = (P j).length) →
        (∀ j < d, WEq L (c j).r (R j) ∧ (c j).r.length = (R j).length) →
        fill (v :: vs) ((List.range d).map fun j => P j ++ rep (w j) (c j).e ++ R j) ∈ L := by
      intro z c hz h1 h2
      have hf : List.Forall₂ (WEq L) ((List.range d).map z)
          ((List.range d).map fun j => P j ++ rep (w j) (c j).e ++ R j) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro j hj
        have hj := List.mem_range.mp hj
        exact (c j).eqv.trans (((h1 j hj).1.app (WEq.refl _)).app (h2 j hj).1)
      simpa using (fill_weq hf (v :: vs) []).mp (by simpa using hz)
    have hA := hres z c hz rP rR
    have hB := hres z' c' hz' rP' rR'
    have hC : fill (v :: vs) ((List.range d).map fun j => a j ++ E j ++ r j) ∈ L := by
      have : (List.range d).map (fun j => a j ++ E j ++ r j) = (List.range d).map y :=
        List.map_congr_left fun j hj => ((har j (List.mem_range.mp hj)).1).symm
      rwa [this]
    rw [← full_map d P R F, fill_full _ _ _ _ (by simp [hv]) (by simp)
      (quiet_map _ _ _ _ _ hq)] at hA
    rw [← full_map d P R F, fill_full _ _ _ _ (by simp [hv]) (by simp)
      (quiet_map _ _ _ _ _ hq')] at hB
    rw [← full_map d a r F, fill_full _ _ _ _ (by simp [hv]) (by simp)
      (quiet_map _ _ _ _ _ hq)] at hC
    have hflags (P R P' R' : ℕ → List A) (es : Tup A) :
        pick ((List.range d).map fun j => (P j, R j, F j)) es =
          pick ((List.range d).map fun j => (P' j, R' j, F j)) es :=
      pick_flags _ _ _ (by simp [Function.comp_def])
    -- the exchange
    have hD : fill (v :: vs) ((List.range d).map fun j => a j ++ E' j ++ r j) ∈ L := by
      rw [← full_map d a r F, fill_full _ _ _ _ (by simp [hv]) (by simp)
        (quiet_map _ _ _ _ _ hq')]
      let k := (pick itR ((List.range d).map E)).length
      rcases Nat.eq_zero_or_pos k with hk | hk
      · -- no flagged component at all
        have h1 : pick itR ((List.range d).map E) = [] := List.length_eq_zero_iff.mp hk
        have h2 := pick_forall (List.range d) P R F E E' (Rel := fun _ _ => True) (by simp)
        have h3 : pick itR ((List.range d).map E') = [] := by
          rw [h1] at h2; exact List.forall₂_nil_left_iff.mp h2
        rw [hflags a r P R] at hC ⊢
        rw [h3]; rw [h1] at hC; exact hC
      · have hkd : k ≤ h := by
          have := pick_length_le itR ((List.range d).map E)
          simp at this
          omega
        have hR0 : ∀ x ∈ itR, x.2.2 = true → x.2.1 ≠ [] := by
          intro x hx hb
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
          have hj := List.mem_range.mp hj
          obtain ⟨r', hr'⟩ := (c j).head (of_decide_eq_true hb)
          have hl := (rR j hj).2
          intro h0
          change R j = [] at h0
          rw [h0, hr'] at hl
          have := List.length_pos_iff.mpr (hw j hj)
          simp at hl
          exact hw j hj hl.1
        have hr0 : ∀ x ∈ itY, x.2.2 = true → x.2.1 ≠ [] := by
          intro x hx hb
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
          exact (har j (List.mem_range.mp hj)).2 hb
        have hrel := pick_forall (List.range d) P R F E E'
          (Rel := fun a b => a ≠ [] ∧ b ≠ [] ∧ τ.ty a = τ.ty b) (by
            intro j hj hb
            have hj := List.mem_range.mp hj
            obtain ⟨m, hm⟩ : ∃ m, (c j).e = m+1 := ⟨(c j).e-1, by
              have := of_decide_eq_true hb; omega⟩
            obtain ⟨m', hm'⟩ : ∃ m, (c' j).e = m+1 := ⟨(c' j).e-1, by
              have := (flag j hj).mp (of_decide_eq_true hb); omega⟩
            refine ⟨?_, ?_, ?_⟩
            · simp [E, hm, rep_succ, hw j hj]
            · simp [E', hm', rep_succ, hw j hj]
            · simp only [E, E', hm, hm', rep_type (hi j hj)])
        have := hS k hk hkd _ _ rfl hrel (ctxOf v vs itR) (ctxOf v vs itY)
          (ctxOf_length _ _ _ _ (by rw [hv, lenR]) (by rw [lenR]; simp))
          (by
            rw [ctxOf_length itY vs ((List.range d).map E) v (by rw [hv, lenY]) (by rw [lenY]; simp),
              show pick itY ((List.range d).map E) = pick itR ((List.range d).map E)
                from hflags a r P R _])
          (inner_ctxOf hR0 _ _) (inner_ctxOf hr0 _ _) hA hB
          (by rw [← hflags a r P R]; exact hC)
        rw [hflags a r P R]
        exact this
    have hle := hmin (fun j => a j ++ E' j ++ r j) (by
      intro j hj
      refine Eq.trans ?_ (congrArg τ.ty (har j hj).1).symm
      by_cases he : 0 < (c j).e
      · obtain ⟨m, hm⟩ : ∃ m, (c j).e = m+1 := ⟨(c j).e-1, by omega⟩
        obtain ⟨m', hm'⟩ : ∃ m, (c' j).e = m+1 := ⟨(c' j).e-1, by
          have := (flag j hj).mp he; omega⟩
        simp only [τ.app, E', hm, hm', rep_type (hi j hj)]
      · have h1 : (c j).e = 0 := by omega
        have h2 : (c' j).e = 0 := by
          have := mt (flag j hj).mpr he; omega
        simp [E', h1, h2]) hD
    have e1 : ∑ j ∈ range d, (y j).length =
        ∑ j ∈ range d, ((a j).length + (r j).length) + ∑ j ∈ range d, (E j).length := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      refine (congrArg List.length (har j (mem_range.mp hj)).1).trans ?_
      simp only [List.length_append, E]; omega
    have e2 : ∑ j ∈ range d, (a j ++ E' j ++ r j).length =
        ∑ j ∈ range d, ((a j).length + (r j).length) + ∑ j ∈ range d, (E' j).length := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [List.length_append]; omega
    rw [e1, e2] at hle
    exact Nat.le_of_add_le_add_left hle
  have h1 := key z z' hz hz' c c' flag rP rP' rR rR'
  have h2 := key z' z hz' hz c' c (fun j hj => (flag j hj).symm) rP' rP rR' rR
  have e : ∀ (z : ℕ → List A) (c : ∀ j, Coll L (w j) (z j) (b j) (y j).length),
      (∀ j < d, WEq L (c j).l (P j) ∧ (c j).l.length = (P j).length) →
      (∀ j < d, WEq L (c j).r (R j) ∧ (c j).r.length = (R j).length) →
      ∑ j ∈ range d, (z j).length = ∑ j ∈ range d, ((P j).length + (R j).length) +
        ∑ j ∈ range d, (rep (w j) (c j).e).length := by
    intro z c h1 h2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [(c j).len, (h1 j hj).2, (h2 j hj).2, rep_length]; omega
  rw [e z c rP rR, e z' c' rP' rR']
  omega

end P13.General
