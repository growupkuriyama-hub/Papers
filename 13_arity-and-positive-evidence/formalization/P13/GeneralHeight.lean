import P13.GeneralGrammar
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-! Lemma 4.2 for arbitrary MCFGs, with a deterministic automaton. The states of
the automaton may form an infinite set, as long as a finite colouring separates
those reached along the word in question.

Every node of a parse of least height is reached from the root by a chain along
which the least height drops by one. On such a chain no label repeats. -/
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

def MinH (G : Grammar A N) (n : ℕ) (X : N) (y : Tup A) : Prop :=
  DerH G n X y ∧ ∀ m < n, ¬ DerH G m X y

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

theorem MinH.descend {n : ℕ} {X : N} {y : Tup A} (h : MinH G (n+2) X y) {vs : Tup A}
    (hv : Ctx G X vs) :
    ∃ Z z us, MinH G (n+1) Z z ∧ Ctx G Z us ∧ fill us z = fill vs y ∧ Sh y z := by
  classical
  obtain ⟨h, hm⟩ := h
  cases h with
  | @node _ _ r hr ys kids =>
    obtain ⟨i, hi, hk⟩ : ∃ i < r.rank, ¬ DerH G n (r.child i) (ys i) := by
      by_contra hc
      push_neg at hc
      exact hm (n+1) (by omega) (.node hr ys hc)
    have hl : ∀ i < r.rank, (ys i).length = G.fan (r.child i) := fun i hi =>
      (kids i hi).der.length
    refine ⟨r.child i, ys i, down vs r i ys, ⟨kids i hi, fun m hm hd => hk (hd.mono (by omega))⟩,
      .step hv hr hi ys fun j hj _ => (kids j hj).der, ?_, Sh_child hr hl hi⟩
    rw [fill_down hr hi hv.length ys (hl i hi), Function.update_eq_self]

theorem MinH.chain (n : ℕ) : ∀ {X : N} {y vs : Tup A}, MinH G (n+1) X y → Ctx G X vs →
    ∃ g : ℕ → N × Tup A × Tup A, g 0 = (X, y, vs) ∧
      (∀ k ≤ n, MinH G (n+1-k) (g k).1 (g k).2.1 ∧ Ctx G (g k).1 (g k).2.2 ∧
        fill (g k).2.2 (g k).2.1 = fill vs y) ∧
      ∀ k ≤ n, ∀ l ≤ k, Sh (g l).2.1 (g k).2.1 := by
  induction n with
  | zero =>
    intro X y vs h hv
    refine ⟨fun _ => (X, y, vs), rfl, fun k hk => ?_, fun _ _ _ _ => Sh.refl _⟩
    obtain rfl : k = 0 := by omega
    exact ⟨h, hv, rfl⟩
  | succ n ih =>
    intro X y vs h hv
    obtain ⟨Z, z, us, h1, h2, h3, h4⟩ := h.descend hv
    obtain ⟨g, g0, g1, g2⟩ := ih h1 h2
    let g' : ℕ → N × Tup A × Tup A := fun k => Nat.casesOn k (X, y, vs) g
    refine ⟨g', rfl, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => exact ⟨h, hv, rfl⟩
      | succ k =>
        obtain ⟨a, b, c⟩ := g1 k (by omega)
        exact ⟨by rw [show n+1+1-(k+1) = n+1-k by omega]; exact a, b, c.trans h3⟩
    · intro k hk l hl
      cases k with
      | zero =>
        obtain rfl : l = 0 := by omega
        exact Sh.refl _
      | succ k =>
        cases l with
        | zero =>
          have := g2 k (by omega) 0 (by omega)
          rw [g0] at this
          exact h4.trans this
        | succ l => exact g2 k (by omega) l (by omega)

/-! ### Runs -/

variable {St C : Type*} (δ : St → A → St)

def run (q : St) (w : List A) : St := w.foldl δ q

theorem run_append (q : St) (u v : List A) : run δ q (u ++ v) = run δ (run δ q u) v :=
  List.foldl_append

/-- Entry state, exit state and emptiness of each component. -/
def states : St → Tup A → Tup A → List (St × St × Bool)
  | q, v :: vs, y :: ys =>
    (run δ q v, run δ (run δ q v) y, y.isEmpty) :: states (run δ (run δ q v) y) vs ys
  | _, _, _ => []

theorem states_length : ∀ {vs y : Tup A} (q : St), vs.length = y.length + 1 →
    (states δ q vs y).length = y.length
  | [], _, _, h => by simp at h
  | _ :: _, [], _, _ => rfl
  | v :: vs, y :: ys, q, h => by
    simp [states, states_length (vs := vs) (y := ys) _ (by simpa using h)]

theorem states_mask : ∀ {vs y : Tup A} (q : St), vs.length = y.length + 1 →
    (states δ q vs y).map (fun e => e.2.2) = y.map List.isEmpty
  | [], _, _, h => by simp at h
  | _ :: _, [], _, _ => rfl
  | v :: vs, y :: ys, q, h => by
    simp [states, states_mask (vs := vs) (y := ys) _ (by simpa using h)]

theorem states_prefix : ∀ {vs y : Tup A} (q : St), ∀ e ∈ states δ q vs y,
    (∃ p u, p ++ u = fill vs y ∧ run δ q p = e.1) ∧ ∃ p u, p ++ u = fill vs y ∧ run δ q p = e.2.1
  | [], _, _, e, h => by simp [states] at h
  | _ :: _, [], _, e, h => by simp [states] at h
  | v :: vs, y :: ys, q, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨⟨v, y ++ fill vs ys, by simp [fill], rfl⟩,
        ⟨v ++ y, fill vs ys, by simp [fill], run_append δ q v y⟩⟩
    · obtain ⟨⟨p, u, h1, h2⟩, ⟨p', u', h3, h4⟩⟩ := states_prefix _ e h
      refine ⟨⟨v ++ y ++ p, u, by simp [fill, ← h1], ?_⟩, ⟨v ++ y ++ p', u', by simp [fill, ← h3], ?_⟩⟩
      · rw [run_append, run_append, h2]
      · rw [run_append, run_append, h4]

/-- Tuples with the same entry and exit states can be exchanged. -/
theorem states_swap : ∀ {vs y vs' y' : Tup A} (q q' : St), vs.length = y.length + 1 →
    vs'.length = y'.length + 1 → states δ q vs y = states δ q' vs' y' →
    run δ q (fill vs y') = run δ q (fill vs y)
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _, [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _ :: _, [], _, _, _, _, _ => rfl
  | _ :: _, [], _ :: _, _ :: _, _, _, _, _, h => by simp [states] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h => by simp [states] at h
  | v :: vs, y :: ys, v' :: vs', y' :: ys', q, q', h, h', e => by
    simp only [states, List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨e1, e2, _⟩, e3⟩ := e
    have e4 : run δ (run δ q v) y' = run δ (run δ q v) y := by rw [e2, e1]
    simp only [fill, run_append, e4]
    exact states_swap (vs := vs) (y := ys) (vs' := vs') (y' := ys') _ _ (by simpa using h)
      (by simpa using h') e3

/-- Lemma 4.2. A shortest word of the language among those leading to its state has a
parse of height at most the number of labels. -/
theorem height_bound [Fintype N] [Fintype C] {f : ℕ} (hF : ∀ X, G.fan X ≤ f) (q₀ : St)
    (c : St → C) {χ : List A} (hχ : χ ∈ lang G)
    (inj : ∀ p u p' u', p ++ u = χ → p' ++ u' = χ → c (run δ q₀ p) = c (run δ q₀ p') →
      run δ q₀ p = run δ q₀ p')
    (hmin : ∀ w ∈ lang G, run δ q₀ w = run δ q₀ χ → χ.length ≤ w.length) :
    DerH G (Fintype.card (N × (Fin f → C × C × Bool))) G.start [χ] := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, MinH G n G.start [χ] :=
    ⟨Nat.find (Der.derH hχ), Nat.find_spec (Der.derH hχ), fun m hm => Nat.find_min _ hm⟩
  by_contra hc
  have hlt : Fintype.card (N × (Fin f → C × C × Bool)) < n := by
    by_contra h
    exact hc (hn.1.mono (by omega))
  obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  obtain ⟨g, _, g1, g2⟩ := hn.chain n .root
  have hfill : fill ([[], []] : Tup A) [χ] = χ := by simp [fill]
  let c' : St × St × Bool → C × C × Bool := fun e => (c e.1, c e.2.1, e.2.2)
  let S (k : ℕ) := states δ q₀ (g k).2.2 (g k).2.1
  let lab : Fin (n+1) → N × (Fin f → C × C × Bool) := fun k =>
    ((g k).1, fun j => (((S k).map c')[j.val]?).getD (c q₀, c q₀, true))
  obtain ⟨a, b, hab, he⟩ : ∃ a b, a < b ∧ lab a = lab b := by
    obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt lab (by simpa using hlt)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  have ha : a.val ≤ n := by omega
  have hb : b.val ≤ n := by omega
  have hab' : a.val < b.val := hab
  obtain ⟨m1, v1, f1⟩ := g1 a ha
  obtain ⟨m2, v2, f2⟩ := g1 b hb
  rw [hfill] at f1 f2
  have hX : (g a).1 = (g b).1 := (Prod.mk.inj he).1
  have l1 : (g a).2.2.length = (g a).2.1.length + 1 := by rw [v1.length, m1.1.der.length]
  have l2 : (g b).2.2.length = (g b).2.1.length + 1 := by rw [v2.length, m2.1.der.length]
  have hlen : (S a).length = (S b).length := by
    rw [states_length δ _ l1, states_length δ _ l2, m1.1.der.length, m2.1.der.length, hX]
  have hS : S a = S b := by
    have hmap : (S a).map c' = (S b).map c' := by
      apply List.ext_getElem (by simp [hlen])
      intro j h1 h2
      have hj : j < f := by
        have := hF (g a).1
        rw [List.length_map, states_length δ _ l1, m1.1.der.length] at h1
        omega
      have := congrFun (Prod.mk.inj he).2 ⟨j, hj⟩
      simpa only [lab, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.getD_some] using this
    apply List.ext_getElem hlen
    intro j h1 h2
    have h3 : c' (S a)[j] = c' (S b)[j] := by
      have := List.getElem_of_eq hmap (i := j) (by simpa using h1)
      simpa using this
    obtain ⟨⟨p, u, p1, p2⟩, ⟨p', u', p3, p4⟩⟩ := states_prefix δ q₀ _ (List.getElem_mem h1)
    obtain ⟨⟨r, v, r1, r2⟩, ⟨r', v', r3, r4⟩⟩ := states_prefix δ q₀ _ (List.getElem_mem h2)
    rw [f1] at p1 p3
    rw [f2] at r1 r3
    simp only [c', Prod.mk.injEq] at h3
    refine Prod.ext ?_ (Prod.ext ?_ h3.2.2)
    · rw [← p2, ← r2]
      exact inj p u r v p1 r1 (by rw [p2, r2]; exact h3.1)
    · rw [← p4, ← r4]
      exact inj p' u' r' v' p3 r3 (by rw [p4, r4]; exact h3.2.1)
  -- put the lower yield at the upper node
  have hsw := states_swap δ q₀ q₀ l1 l2 hS
  rw [f1] at hsw
  have hle := hmin _ (v1.accepts (y := (g b).2.1) (by rw [hX]; exact m2.1.der)) hsw
  have hsh := g2 b hb a (by omega)
  have hlb : (g b).2.1.length = (g a).2.1.length := by
    rw [m1.1.der.length, m2.1.der.length, hX]
  have e1 := congrArg List.length f1
  rw [length_fill l1] at e1
  rw [length_fill (by rw [l1, hlb])] at hle
  have htot : total (g a).2.1 = total (g b).2.1 := le_antisymm (by omega) hsh.1
  have hmask : (g a).2.1.map List.isEmpty = (g b).2.1.map List.isEmpty := by
    rw [← states_mask δ q₀ l1, ← states_mask δ q₀ l2]
    exact congrArg _ hS
  have hW := hsh.2 htot
  have hcount : (nz (g a).2.1).length = (nz (g b).2.1).length := by
    have key : ∀ y : Tup A, (nz y).length = ((y.map List.isEmpty).filter (!·)).length := by
      intro y; rw [List.filter_map]; simp [nz, Function.comp_def]
    rw [key, key, hmask]
  have hy := eq_of_nz hmask (hW.2 hcount)
  exact m1.2 (n+1-b) (by omega) (by rw [hX, hy]; exact m2.1)

end P13.General
