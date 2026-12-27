import P13.GeneralGrammar
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-! Derivations of bounded height, and the comparison of the components of a node with
those of a node below it, for Lemma 4.2. -/
namespace P13.General

open Finset

variable {A N : Type*}

/-- Derivations of height at most n. -/
inductive DerH (G : Grammar A N) : ℕ → N → Tup A → Prop
  | node {n : ℕ} {X : N} {r : Rule A N} (h : (X, r) ∈ G.rules) (ys : ℕ → Tup A)
      (kids : ∀ i < r.rank, DerH G n (r.child i) (ys i)) : DerH G (n+1) X (r.eval ys)

variable {G : Grammar A N}

theorem DerH.der {n : ℕ} {X : N} {y : Tup A} (h : DerH G n X y) : Der G X y := by
  induction h with
  | node h ys _ ih => exact .node h ys ih

theorem DerH.mono {n : ℕ} {X : N} {y : Tup A} (h : DerH G n X y) :
    ∀ {m : ℕ}, n ≤ m → DerH G m X y := by
  induction h with
  | node h ys _ ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    exact .node h ys fun i hi => ih i hi (by omega)

theorem Der.derH {X : N} {y : Tup A} (h : Der G X y) : ∃ n, DerH G n X y := by
  induction h with
  | @node X r h ys _ ih =>
    choose! n hn using ih
    exact ⟨_, .node h ys fun i hi => (hn i hi).mono
      (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))⟩

/-! ### Nonempty components -/

def nz (y : Tup A) : Tup A := y.filter fun x => !x.isEmpty

/-- The nonempty components of y are obtained by joining consecutive components of z;
if there are equally many, they are the same. -/
def W (y z : Tup A) : Prop :=
  (nz y).length ≤ (nz z).length ∧ ((nz y).length = (nz z).length → nz y = nz z)

theorem W.refl (y : Tup A) : W y y := ⟨le_rfl, fun _ => rfl⟩

theorem W.trans {x y z : Tup A} (h : W x y) (h' : W y z) : W x z :=
  ⟨h.1.trans h'.1, fun e => by
    have h1 := h.1
    have h2 := h'.1
    exact (h.2 (by omega)).trans (h'.2 (by omega))⟩

theorem W.app {x y x' y' : Tup A} (h : W x y) (h' : W x' y') : W (x ++ x') (y ++ y') := by
  have h1 := h.1
  have h2 := h'.1
  simp only [W, nz, List.filter_append, List.length_append] at *
  exact ⟨by omega, fun e => by rw [h.2 (by omega), h'.2 (by omega)]⟩

theorem nz_flatten (M : Tup A) : (nz M).flatten = M.flatten := by
  induction M with
  | nil => rfl
  | cons x M ih => cases x <;> simp_all [nz]

theorem W_flatten (M : Tup A) : W [M.flatten] M := by
  have e := nz_flatten M
  rcases h : nz M with _ | ⟨x, l⟩
  · rw [h] at e
    simp only [W, h]
    rw [← e]; simp [nz]
  · have hx : x ≠ [] := by
      have : x ∈ nz M := by simp [h]
      simpa [nz] using (List.mem_filter.mp this).2
    have hM : M.flatten ≠ [] := by rw [← e, h]; simp [hx]
    have h1 : nz [M.flatten] = [M.flatten] := by simp [nz, hM]
    simp only [W, h, h1]
    refine ⟨by simp, fun hl => ?_⟩
    have : l = [] := by simpa using hl.symm
    subst this
    rw [← e, h]; simp

theorem eq_of_nz : ∀ {y z : Tup A}, y.map List.isEmpty = z.map List.isEmpty → nz y = nz z → y = z
  | [], [], _, _ => rfl
  | [] :: y, [] :: z, h, h' => by
    rw [eq_of_nz (y := y) (z := z) (by simpa using h) (by simpa [nz] using h')]
  | (a :: x) :: y, (a' :: x') :: z, h, h' => by
    have h1 : a :: x = a' :: x' ∧ nz y = nz z := by simpa [nz] using h'
    rw [h1.1, eq_of_nz (y := y) (z := z) (by simpa using h) h1.2]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | [] :: _, (_ :: _) :: _, h, _ => by simp at h
  | (_ :: _) :: _, [] :: _, h, _ => by simp at h

theorem comp_length_le (y : Tup A) (j : ℕ) : (comp y j).length ≤ total y := by
  induction y generalizing j with
  | nil => simp [comp]
  | cons x y ih =>
    cases j with
    | zero => simp [comp, total]
    | succ j =>
      have := ih j
      simp only [comp, total, List.getElem?_cons_succ, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem spell_silent {i : ℕ} {ys : ℕ → Tup A} : ∀ (l : List (Sym A)), letters l = 0 →
    (∀ p ∈ vars l, p.1 ≠ i → comp (ys p.1) p.2 = []) →
    spell ys l = (((vars l).filter fun p => decide (p.1 = i)).map
      fun p => comp (ys i) p.2).flatten
  | [], _, _ => rfl
  | Sum.inl _ :: l, h, _ => by simp [letters] at h
  | Sum.inr p :: l, h, h' => by
    have ih := spell_silent l h fun q hq => h' q (by simp [vars, hq])
    by_cases hp : p.1 = i
    · simp [spell, vars, hp, ih]
    · simp [spell, vars, hp, ih, h' p (by simp [vars]) hp]

theorem W_rows {i : ℕ} {ys : ℕ → Tup A} (rows : List (List (Sym A))) :
    letters rows.flatten = 0 →
    (∀ p ∈ vars rows.flatten, p.1 ≠ i → comp (ys p.1) p.2 = []) →
    W (rows.map (spell ys)) (((vars rows.flatten).filter fun p => decide (p.1 = i)).map
      fun p => comp (ys i) p.2) := by
  induction rows with
  | nil => intro _ _; exact W.refl _
  | cons row rows ih =>
    intro h h'
    simp only [List.flatten_cons, letters_append, vars_append, List.mem_append] at h h' ⊢
    rw [List.filter_append, List.map_append, List.map_cons, ← List.singleton_append,
      spell_silent row (by omega) fun p hp => h' p (Or.inl hp)]
    exact (W_flatten _).app (ih (by omega) fun p hp => h' p (Or.inr hp))

/-- Going down to a node: the length does not grow, and if it stays the same,
the nonempty components are only cut further. -/
def Sh (y z : Tup A) : Prop := total z ≤ total y ∧ (total y = total z → W y z)

theorem Sh.refl (y : Tup A) : Sh y y := ⟨le_rfl, fun _ => W.refl _⟩

theorem Sh.trans {x y z : Tup A} (h : Sh x y) (h' : Sh y z) : Sh x z :=
  ⟨h'.1.trans h.1, fun e => by
    have h1 := h.1
    have h2 := h'.1
    exact (h.2 (by omega)).trans (h'.2 (by omega))⟩

theorem Sh_child {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {ys : ℕ → Tup A}
    (hy : ∀ i < r.rank, (ys i).length = G.fan (r.child i)) {i : ℕ} (hi : i < r.rank) :
    Sh (r.eval ys) (ys i) := by
  have ht := total_eval hr hy
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr hi)] at ht
  refine ⟨by omega, fun e => ?_⟩
  have hz : ∑ j ∈ (range r.rank).erase i, total (ys j) = 0 := by omega
  have h := W_rows (i := i) (ys := ys) r.body (by omega) (by
    intro p hp hpi
    have h1 := Finset.sum_eq_zero_iff.mp hz p.1
      (Finset.mem_erase.mpr ⟨hpi, mem_range.mpr (G.bound _ _ hr p hp)⟩)
    have h2 := comp_length_le (ys p.1) p.2
    exact List.length_eq_zero_iff.mp (by omega))
  rw [G.ordered _ _ hr i hi, List.map_map, ← hy i hi] at h
  have e : (List.range (ys i).length).map ((fun p : ℕ × ℕ => comp (ys i) p.2) ∘ fun j => (i, j)) =
      ys i := comp_range _
  rwa [e] at h

end P13.General
