import P13.GeneralHeight
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-! Derivation trees of arbitrary MCFGs, and Lemma 4.2 as printed: a parse with
fewest nodes, a nondeterministic automaton without epsilon transitions, and the
bound |V|(n²+1)^f for the number of nodes on each path. -/
namespace P13.General

open Finset

variable {A N : Type*}

/-- Derivation trees. -/
inductive PT (G : Grammar A N) : N → Type _
  | node {X : N} (r : Rule A N) (h : (X, r) ∈ G.rules) (kids : ∀ i : Fin r.rank, PT G (r.child i)) :
      PT G X

variable {G : Grammar A N}

/-- Values of the children as a sequence. -/
def seqOf {r : ℕ} (f : Fin r → Tup A) : ℕ → Tup A := fun i => if h : i < r then f ⟨i, h⟩ else []

theorem seqOf_lt {r : ℕ} (f : Fin r → Tup A) (i : Fin r) : seqOf f i = f i := by simp [seqOf]

namespace PT

def yield : ∀ {X : N}, PT G X → Tup A
  | _, node r _ kids => r.eval (seqOf fun i => (kids i).yield)

def nodes : ∀ {X : N}, PT G X → ℕ
  | _, node _ _ kids => 1 + ∑ i, (kids i).nodes

/-- The largest number of nodes on a path. -/
def height : ∀ {X : N}, PT G X → ℕ
  | _, node _ _ kids => 1 + univ.sup fun i => (kids i).height

theorem derH : ∀ {X : N} (t : PT G X), DerH G t.height X t.yield
  | _, node r h kids => by
    rw [height, add_comm]
    refine DerH.node h _ fun i hi => ?_
    rw [seqOf_lt _ ⟨i, hi⟩]
    exact ((kids ⟨i, hi⟩).derH).mono (Finset.le_sup (f := fun i => (kids i).height) (mem_univ _))

theorem der {X : N} (t : PT G X) : Der G X t.yield := t.derH.der

end PT

theorem DerH.tree {n : ℕ} {X : N} {y : Tup A} (h : DerH G n X y) :
    ∃ t : PT G X, t.yield = y ∧ t.height ≤ n := by
  induction h with
  | @node n X r hr ys _ ih =>
    choose t h1 h2 using ih
    refine ⟨.node r hr fun i => t i.val i.isLt, ?_, ?_⟩
    · refine eval_congr hr fun i hi => ?_
      rw [seqOf_lt _ ⟨i, hi⟩]; exact h1 i hi
    · rw [PT.height, add_comm]
      exact Nat.add_le_add_right (Finset.sup_le fun i _ => h2 i.val i.isLt) 1

theorem Der.tree {X : N} {y : Tup A} (h : Der G X y) : ∃ t : PT G X, t.yield = y := by
  obtain ⟨n, hn⟩ := h.derH
  obtain ⟨t, ht, _⟩ := hn.tree
  exact ⟨t, ht⟩

/-! ### Runs of a nondeterministic automaton -/

variable {Q : Type*} (step : Q → A → Q → Prop)

inductive Path : Q → List A → Q → Prop
  | nil (q : Q) : Path q [] q
  | cons {q q' q'' : Q} {a : A} {w : List A} (h : step q a q') (hp : Path q' w q'') :
      Path q (a :: w) q''

variable {step}

theorem Path.append {q q' q'' : Q} {u v : List A} (h : Path step q u q') (h' : Path step q' v q'') :
    Path step q (u ++ v) q'' := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

/-- The states of a run, by position. -/
def Follows (step : Q → A → Q → Prop) (ρ : ℕ → Q) : ℕ → List A → Prop
  | _, [] => True
  | p, a :: w => step (ρ p) a (ρ (p+1)) ∧ Follows step ρ (p+1) w

theorem Path.follows {q q' : Q} {w : List A} (h : Path step q w q') : ∀ p, ∃ ρ : ℕ → Q, ρ p = q ∧
    ρ (p + w.length) = q' ∧ Follows step ρ p w := by
  induction h with
  | nil q => intro p; exact ⟨fun _ => q, rfl, rfl, trivial⟩
  | @cons q q₁ q₂ a w hs _ ih =>
    intro p
    obtain ⟨ρ, h1, h2, h3⟩ := ih (p+1)
    have key : ∀ (w : List A) (m : ℕ), p < m → Follows step ρ m w →
        Follows step (fun i => if i = p then q else ρ i) m w := by
      intro w
      induction w with
      | nil => intro _ _ _; trivial
      | cons b w ih =>
        intro m hm h
        exact ⟨by simpa [hm.ne', (show m+1 ≠ p by omega)] using h.1, ih _ (by omega) h.2⟩
    refine ⟨fun i => if i = p then q else ρ i, by simp, ?_, ?_, key w _ (by omega) h3⟩
    · simp only [List.length_cons, show p + (w.length+1) ≠ p by omega, if_false]
      rw [← h2]; congr 1; omega
    · simpa [h1] using hs

theorem follows_append {ρ : ℕ → Q} : ∀ {u v : List A} {p : ℕ}, Follows step ρ p (u ++ v) ↔
    Follows step ρ p u ∧ Follows step ρ (p + u.length) v
  | [], v, p => by simp [Follows]
  | a :: u, v, p => by
    simp only [List.cons_append, Follows, follows_append (u := u), List.length_cons, and_assoc]
    rw [show p + 1 + u.length = p + (u.length + 1) by omega]

theorem Follows.path {ρ : ℕ → Q} : ∀ {w : List A} {p : ℕ}, Follows step ρ p w →
    Path step (ρ p) w (ρ (p + w.length))
  | [], _, _ => .nil _
  | a :: w, p, h => by
    have := h.2.path
    rw [show p + 1 + w.length = p + (a :: w).length by simp; omega] at this
    exact .cons h.1 this

/-- Entry and exit states of the nonempty components, and a mark for the empty ones. -/
def marksOf (ρ : ℕ → Q) : ℕ → Tup A → Tup A → List (Option (Q × Q))
  | p, v :: vs, y :: ys =>
    (if y.isEmpty then none else some (ρ (p + v.length), ρ (p + v.length + y.length))) ::
      marksOf ρ (p + v.length + y.length) vs ys
  | _, _, _ => []

theorem marksOf_length (ρ : ℕ → Q) : ∀ {vs y : Tup A} (p : ℕ), vs.length = y.length + 1 →
    (marksOf ρ p vs y).length = y.length
  | [], _, _, h => by simp at h
  | _ :: _, [], _, _ => rfl
  | v :: vs, y :: ys, p, h => by
    simp [marksOf, marksOf_length ρ (vs := vs) (y := ys) _ (by simpa using h)]

theorem marksOf_mask (ρ : ℕ → Q) : ∀ {vs y : Tup A} (p : ℕ), vs.length = y.length + 1 →
    (marksOf ρ p vs y).map Option.isNone = y.map List.isEmpty
  | [], _, _, h => by simp at h
  | _ :: _, [], _, _ => rfl
  | v :: vs, y :: ys, p, h => by
    simp only [marksOf, List.map_cons, marksOf_mask ρ (vs := vs) (y := ys) _ (by simpa using h)]
    cases y <;> simp

/-- The construction before Lemma 4.2: tuples with the same states and marks can be exchanged. -/
theorem marks_swap {ρ : ℕ → Q} : ∀ {vs y vs' y' : Tup A} {p p' : ℕ}, vs.length = y.length + 1 →
    vs'.length = y'.length + 1 → Follows step ρ p (fill vs y) → Follows step ρ p' (fill vs' y') →
    marksOf ρ p vs y = marksOf ρ p' vs' y' →
    Path step (ρ p) (fill vs y') (ρ (p + (fill vs y).length))
  | [], _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, _, [], _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _ :: _, [], _, _, _, _, h, _, _ => h.path
  | _ :: _, [], _ :: _, _ :: _, _, _, _, _, _, _, h => by simp [marksOf] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, h => by simp [marksOf] at h
  | v :: vs, y :: ys, v' :: vs', y' :: ys', p, p', h, h', f, f', e => by
    simp only [marksOf, List.cons.injEq] at e
    simp only [fill, List.append_assoc] at f f'
    obtain ⟨f1, f2⟩ := follows_append.mp f
    obtain ⟨f2, f3⟩ := follows_append.mp f2
    obtain ⟨g1, g2⟩ := follows_append.mp f'
    obtain ⟨g2, g3⟩ := follows_append.mp g2
    have ih := marks_swap (vs := vs) (y := ys) (vs' := vs') (y' := ys') (by simpa using h)
      (by simpa using h') f3 g3 e.2
    have hy : Path step (ρ (p + v.length)) y' (ρ (p + v.length + y.length)) := by
      rcases y with _ | ⟨a, y⟩ <;> rcases y' with _ | ⟨a', y'⟩
      · exact .nil _
      · simp at e
      · simp at e
      · have e1 := e.1
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, Option.some.injEq,
          Prod.mk.injEq] at e1
        rw [e1.1, e1.2]; exact g2.path
    have := f1.path.append (hy.append ih)
    simp only [fill, List.length_append, List.append_assoc]
    rwa [show p + (v.length + (y.length + (fill vs ys).length)) =
      p + v.length + y.length + (fill vs ys).length by omega]

/-! ### Replacing a subtree -/

/-- t is the subtree at a node of a sentence tree with n nodes, and vs are the words
around it. -/
structure At (n : ℕ) (χ : List A) {X : N} (t : PT G X) (vs : Tup A) : Prop where
  len : vs.length = G.fan X + 1
  word : fill vs t.yield = χ
  plug : ∀ t' : PT G X, ∃ T : PT G G.start, T.yield = [fill vs t'.yield] ∧
    T.nodes + t.nodes = n + t'.nodes

theorem yield_start (T : PT G G.start) : ∃ w, T.yield = [w] := by
  have h := T.der.length
  rw [G.start_fan] at h
  exact List.length_eq_one_iff.mp h

theorem At.root (T : PT G G.start) {χ : List A} (h : T.yield = [χ]) : At T.nodes χ T [[], []] := by
  refine ⟨by simp [G.start_fan], by simp [h, fill], fun t' => ⟨t', ?_, by omega⟩⟩
  obtain ⟨w, hw⟩ := yield_start t'
  simp [hw, fill]

theorem At.child {n : ℕ} {χ : List A} {X : N} {r : Rule A N} {hr : (X, r) ∈ G.rules}
    {kids : ∀ i : Fin r.rank, PT G (r.child i)} {vs : Tup A} (h : At n χ (.node r hr kids) vs)
    (i : Fin r.rank) : At n χ (kids i) (down vs r i (seqOf fun i => (kids i).yield)) := by
  classical
  have hl : (kids i).yield.length = G.fan (r.child i) := (kids i).der.length
  refine ⟨down_length hr i.isLt _ _, ?_, fun t' => ?_⟩
  · rw [fill_down hr i.isLt h.len _ hl, ← seqOf_lt (fun i => (kids i).yield) i,
      Function.update_eq_self]
    exact h.word
  · obtain ⟨T, h1, h2⟩ := h.plug (.node r hr (Function.update kids i t'))
    refine ⟨T, ?_, ?_⟩
    · rw [h1, fill_down hr i.isLt h.len _ t'.der.length]
      congr 2
      refine eval_congr hr fun j hj => ?_
      rw [seqOf_lt _ ⟨j, hj⟩]
      by_cases hji : (⟨j, hj⟩ : Fin r.rank) = i
      · subst hji; simp
      · have : j ≠ i := fun e => hji (Fin.ext e)
        rw [Function.update_of_ne hji, Function.update_of_ne this, seqOf_lt _ ⟨j, hj⟩]
    · simp only [PT.nodes] at h2
      rw [← Finset.add_sum_erase _ (fun j => (Function.update kids i t' j).nodes) (mem_univ i),
        ← Finset.add_sum_erase _ (fun j => (kids j).nodes) (mem_univ i)] at h2
      have : ∑ j ∈ univ.erase i, (Function.update kids i t' j).nodes =
          ∑ j ∈ univ.erase i, (kids j).nodes :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this, Function.update_self] at h2
      omega

/-- The nodes on a longest path. -/
theorem long_path {n : ℕ} {χ : List A} : ∀ {X : N} (t : PT G X) {vs : Tup A}, At n χ t vs →
    ∃ g : ℕ → (X : N) × PT G X × Tup A, (g 0) = ⟨X, t, vs⟩ ∧
      (∀ k < t.height, At n χ (g k).2.1 (g k).2.2) ∧
      ∀ k < t.height, ∀ l < k, Sh (g l).2.1.yield (g k).2.1.yield ∧
        (g k).2.1.nodes < (g l).2.1.nodes
  | X, .node r hr kids, vs, h => by
    classical
    rcases Nat.eq_zero_or_pos r.rank with h0 | h0
    · have hh : (PT.node r hr kids).height = 1 := by
        have : IsEmpty (Fin r.rank) := by rw [h0]; infer_instance
        simp [PT.height]
      refine ⟨fun _ => ⟨X, .node r hr kids, vs⟩, rfl, fun _ _ => h, fun k hk l hl => ?_⟩
      omega
    · have : Nonempty (Fin r.rank) := ⟨⟨0, h0⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup univ univ_nonempty fun i => (kids i).height
      obtain ⟨g, g0, g1, g2⟩ := long_path (kids i) (h.child i)
      have hh : (PT.node r hr kids).height = (kids i).height + 1 := by
        rw [PT.height, hi, add_comm]
      have hsh : Sh (PT.node r hr kids).yield (kids i).yield := by
        have := Sh_child hr (ys := seqOf fun i => (kids i).yield)
          (fun j hj => by rw [seqOf_lt _ ⟨j, hj⟩]; exact (kids ⟨j, hj⟩).der.length) i.isLt
        rwa [seqOf_lt] at this
      have hnd : (kids i).nodes < (PT.node r hr kids).nodes := by
        have : (kids i).nodes ≤ ∑ i, (kids i).nodes :=
          Finset.single_le_sum (f := fun i => (kids i).nodes) (fun _ _ => Nat.zero_le _) (mem_univ i)
        simp only [PT.nodes]; omega
      let g' : ℕ → (X : N) × PT G X × Tup A := fun k => Nat.casesOn k ⟨X, .node r hr kids, vs⟩ g
      refine ⟨g', rfl, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => exact h
        | succ k => exact g1 k (by omega)
      · intro k hk l hl
        cases k with
        | zero => omega
        | succ k =>
          cases l with
          | zero =>
            change Sh _ (g k).2.1.yield ∧ (g k).2.1.nodes < _
            cases k with
            | zero => rw [g0]; exact ⟨hsh, hnd⟩
            | succ k =>
              have := g2 (k+1) (by omega) 0 (by omega)
              rw [g0] at this
              exact ⟨hsh.trans this.1, this.2.trans hnd⟩
          | succ l => exact g2 k (by omega) l (by omega)

theorem recast {X Y : N} (h : X = Y) (t : PT G Y) :
    ∃ t' : PT G X, t'.yield = t.yield ∧ t'.nodes = t.nodes := by
  subst h; exact ⟨t, rfl, rfl⟩

/-- Lemma 4.2 as printed. Let χ be a shortest word of the language with a run from q₀ to a
state in F, and T a parse of χ with fewest nodes. Then every path of T has at most
|V|(n²+1)^f nodes, where n is the number of states. -/
theorem fewest_nodes_height [Fintype N] [Fintype Q] {f : ℕ} (hF : ∀ X, G.fan X ≤ f) {q₀ : Q}
    {F : Set Q} {χ : List A} (hrun : ∃ q ∈ F, Path step q₀ χ q)
    (hmin : ∀ w ∈ lang G, (∃ q ∈ F, Path step q₀ w q) → χ.length ≤ w.length)
    (T : PT G G.start) (hT : T.yield = [χ])
    (hfew : ∀ T' : PT G G.start, T'.yield = [χ] → T.nodes ≤ T'.nodes) :
    T.height ≤ Fintype.card N * (Fintype.card Q^2 + 1)^f := by
  classical
  obtain ⟨q, hq, hp⟩ := hrun
  obtain ⟨ρ, r0, r1, r2⟩ := hp.follows 0
  by_contra hc
  push_neg at hc
  obtain ⟨g, _, g1, g2⟩ := long_path T (At.root T hT)
  let S (k : ℕ) := marksOf ρ 0 (g k).2.2 (g k).2.1.yield
  let lab : Fin T.height → N × (Fin f → Option (Q × Q)) := fun k =>
    ((g k).1, fun j => ((S k)[j.val]?).getD none)
  have hcard : Fintype.card (N × (Fin f → Option (Q × Q))) < Fintype.card (Fin T.height) := by
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, sq] using hc
  obtain ⟨a, b, hab, he⟩ : ∃ a b, a < b ∧ lab a = lab b := by
    obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt lab hcard
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  have hA := g1 a a.isLt
  have hB := g1 b b.isLt
  obtain ⟨hsh, hnd⟩ := g2 b b.isLt a hab
  have hX : (g a).1 = (g b).1 := (Prod.mk.inj he).1
  have la := (g a).2.1.der.length
  have lb := (g b).2.1.der.length
  have l1 : (g a).2.2.length = (g a).2.1.yield.length + 1 := by rw [hA.len, la]
  have l2 : (g b).2.2.length = (g b).2.1.yield.length + 1 := by rw [hB.len, lb]
  have hS : S a = S b := by
    have hlen : (S a).length = (S b).length := by
      rw [marksOf_length ρ _ l1, marksOf_length ρ _ l2, la, lb, hX]
    apply List.ext_getElem hlen
    intro j h1 h2
    have hj : j < f := by
      have := hF (g a).1
      rw [marksOf_length ρ _ l1, la] at h1
      omega
    have := congrFun (Prod.mk.inj he).2 ⟨j, hj⟩
    simpa only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
      using this
  have hmask : (g a).2.1.yield.map List.isEmpty = (g b).2.1.yield.map List.isEmpty := by
    rw [← marksOf_mask ρ 0 l1, ← marksOf_mask ρ 0 l2]
    exact congrArg _ hS
  have hsw := marks_swap l1 l2 (by rw [hA.word]; exact r2) (by rw [hB.word]; exact r2) hS
  rw [hA.word, r0, r1] at hsw
  -- put the lower subtree at the upper node
  obtain ⟨t', ht, hn⟩ := recast hX (g b).2.1
  obtain ⟨T', h1, h2⟩ := hA.plug t'
  rw [ht] at h1
  rw [hn] at h2
  have hmem : fill (g a).2.2 (g b).2.1.yield ∈ lang G := by
    have := T'.der
    rwa [h1] at this
  have hle := hmin _ hmem ⟨q, hq, hsw⟩
  have e1 := congrArg List.length hA.word
  rw [length_fill l1] at e1
  have hll : (g b).2.1.yield.length = (g a).2.1.yield.length := by rw [la, lb, hX]
  rw [length_fill (by rw [l1, hll])] at hle
  have htot : total (g a).2.1.yield = total (g b).2.1.yield := le_antisymm (by omega) hsh.1
  have hcount : (nz (g a).2.1.yield).length = (nz (g b).2.1.yield).length := by
    have key : ∀ y : Tup A, (nz y).length = ((y.map List.isEmpty).filter (!·)).length := by
      intro y; rw [List.filter_map]; simp [nz, Function.comp_def]
    rw [key, key, hmask]
  have hy := eq_of_nz hmask ((hsh.2 htot).2 hcount)
  rw [← hy, hA.word] at h1
  have := hfew T' h1
  omega

/-- A parse with fewest nodes exists. -/
theorem exists_fewest {χ : List A} (h : χ ∈ lang G) : ∃ T : PT G G.start, T.yield = [χ] ∧
    ∀ T' : PT G G.start, T'.yield = [χ] → T.nodes ≤ T'.nodes := by
  classical
  have hex : ∃ n, ∃ T : PT G G.start, T.yield = [χ] ∧ T.nodes = n := by
    obtain ⟨T, hT⟩ := Der.tree h; exact ⟨_, T, hT, rfl⟩
  obtain ⟨T, h1, h2⟩ := Nat.find_spec hex
  exact ⟨T, h1, fun T' h' => by rw [h2]; exact Nat.find_min' hex ⟨T', h', rfl⟩⟩

end P13.General
