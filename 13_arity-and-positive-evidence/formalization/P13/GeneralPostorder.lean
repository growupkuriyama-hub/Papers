import P13.GeneralTree
import P13.GeneralExchange
import P13.GeneralDense
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Lemma 5.3 as printed, for arbitrary MCFGs. A selection of disjoint subtrees of a
tree is a tree in which some nodes are reset. The postorder visits give a list of
selections. -/
namespace P13.General

open Finset

variable {A N : Type*} {G : Grammar A N}

/-- One shortest yield for each nonterminal. -/
structure Fixed (G : Grammar A N) where
  y : N → Tup A
  der : ∀ X, Der G X (y X)
  len : ∀ X, total (y X) = mu G X

theorem exists_fixed (hG : Trim G) : Nonempty (Fixed G) := by
  choose y h1 h2 using mu_attained hG
  exact ⟨⟨y, h1, h2⟩⟩

/-- A selection of pairwise disjoint subtrees of t, to be reset. -/
inductive Sel : ∀ {X : N}, PT G X → Type _
  | reset {X : N} (t : PT G X) : Sel t
  | keep {X : N} (r : Rule A N) (h : (X, r) ∈ G.rules) (kids : ∀ i : Fin r.rank, PT G (r.child i))
      (s : ∀ i, Sel (kids i)) : Sel (.node r h kids)

namespace Sel

/-- The yield after the reset. -/
def yield (Y : Fixed G) : ∀ {X : N} {t : PT G X}, Sel t → Tup A
  | X, _, reset _ => Y.y X
  | _, _, keep r _ _ s => r.eval (seqOf fun i => (s i).yield Y)

/-- Number of reset subtrees. -/
def count : ∀ {X : N} {t : PT G X}, Sel t → ℕ
  | _, _, reset _ => 1
  | _, _, keep _ _ _ s => ∑ i, (s i).count

/-- Letters of the fixed yields that are present. -/
noncomputable def inserted : ∀ {X : N} {t : PT G X}, Sel t → ℕ
  | X, _, reset _ => mu G X
  | _, _, keep _ _ _ s => ∑ i, (s i).inserted

/-- Nothing is reset. -/
def none : ∀ {X : N} (t : PT G X), Sel t
  | _, .node r h kids => keep r h kids fun i => none (kids i)

theorem der (Y : Fixed G) : ∀ {X : N} {t : PT G X} (s : Sel t), Der G X (s.yield Y)
  | X, _, reset _ => Y.der X
  | _, _, keep r h kids s => .node h _ fun i hi => by
    rw [seqOf_lt _ ⟨i, hi⟩]; exact (s ⟨i, hi⟩).der Y

theorem none_yield (Y : Fixed G) : ∀ {X : N} (t : PT G X), (none t).yield Y = t.yield
  | _, .node r h kids => by
    refine eval_congr h fun i hi => ?_
    rw [seqOf_lt _ ⟨i, hi⟩, seqOf_lt _ ⟨i, hi⟩]
    exact none_yield Y (kids ⟨i, hi⟩)

theorem none_count : ∀ {X : N} (t : PT G X), (none t).count = 0
  | _, .node _ _ kids => Finset.sum_eq_zero fun i _ => none_count (kids i)

theorem none_inserted : ∀ {X : N} (t : PT G X), (none t).inserted = 0
  | _, .node _ _ kids => Finset.sum_eq_zero fun i _ => none_inserted (kids i)

theorem total_keep (Y : Fixed G) {X : N} (r : Rule A N) (h : (X, r) ∈ G.rules)
    (kids : ∀ i : Fin r.rank, PT G (r.child i)) (s : ∀ i, Sel (kids i)) :
    total ((keep r h kids s).yield Y) =
      letters r.body.flatten + ∑ i, total ((s i).yield Y) := by
  rw [yield, total_eval h fun i hi => by
    rw [seqOf_lt _ ⟨i, hi⟩]; exact ((s ⟨i, hi⟩).der Y).length, Finset.sum_range]
  simp only [seqOf_lt]

end Sel

/-- The rule at the root. -/
def PT.rule : ∀ {X : N}, PT G X → Rule A N
  | _, .node r _ _ => r

/-- A visit: the visited node with its rule, and the selection after the visit. -/
abbrev Visit {X : N} (t : PT G X) := (N × Rule A N) × Sel t

/-- Children before i are finished, child i is in state s, the later ones are untouched. -/
def mixSel {r : Rule A N} (kids : ∀ i : Fin r.rank, PT G (r.child i)) (i : Fin r.rank)
    (s : Sel (kids i)) : ∀ j, Sel (kids j) := fun j =>
  if h : j = i then h ▸ s else if j < i then .reset _ else .none _

/-- The visits in postorder, each child finished before the next one starts. -/
def visits : ∀ {X : N} (t : PT G X), List (Visit t)
  | X, .node r h kids =>
    (List.finRange r.rank).flatMap (fun i =>
      (visits (kids i)).map fun v => (v.1, .keep r h kids (mixSel kids i v.2))) ++
    [((X, r), .reset _)]

/-- Every node is visited exactly once. -/
theorem visits_length : ∀ {X : N} (t : PT G X), (visits t).length = t.nodes
  | X, .node r h kids => by
    have ih := fun i => visits_length (kids i)
    simp only [visits, List.length_append, List.length_flatMap, List.length_map, ih,
      List.length_singleton, PT.nodes]
    rw [add_comm, ← List.ofFn_eq_map, List.sum_ofFn]

variable (Y : Fixed G)

/-- Consecutive visits, starting from length a: at each visit of a node with head X and rule
π the length drops by μ(π) - μ(X), which lies between 0 and τ. -/
inductive Drops (T : ℕ) : ℕ → List ((N × Rule A N) × ℕ) → ℕ → Prop
  | nil (a : ℕ) : Drops T a [] a
  | cons {a b c : ℕ} {x : N × Rule A N} {l : List ((N × Rule A N) × ℕ)}
      (h : a + mu G x.1 = b + ruleMu G x.2) (h1 : mu G x.1 ≤ ruleMu G x.2) (h2 : ruleMu G x.2 ≤ T)
      (hl : Drops T b l c) : Drops T a ((x, b) :: l) c

theorem Drops.append {T a b c : ℕ} {l m : List ((N × Rule A N) × ℕ)} (h : Drops (G := G) T a l b)
    (h' : Drops (G := G) T b m c) : Drops (G := G) T a (l ++ m) c := by
  induction h with
  | nil => exact h'
  | cons h h1 h2 _ ih => exact .cons h h1 h2 (ih h')

theorem Drops.shift {T a c : ℕ} {l : List ((N × Rule A N) × ℕ)} (h : Drops (G := G) T a l c)
    (k : ℕ) : Drops (G := G) T (k+a) (l.map fun x => (x.1, k+x.2)) (k+c) := by
  induction h with
  | nil => exact .nil _
  | cons h h1 h2 _ ih => exact .cons (by simp only; omega) h1 h2 ih

theorem mix_total {r : Rule A N} (kids : ∀ i : Fin r.rank, PT G (r.child i)) (i : Fin r.rank)
    (s : Sel (kids i)) : ∑ j, total ((mixSel kids i s j).yield Y) =
      ((∑ j ∈ univ.filter (· < i), mu G (r.child j)) +
        ∑ j ∈ univ.filter (i < ·), total (kids j).yield) + total (s.yield Y) := by
  classical
  have h : ∀ j, total ((mixSel kids i s j).yield Y) =
      (if j < i then mu G (r.child j) else 0) + (if i < j then total (kids j).yield else 0) +
        (if j = i then total (s.yield Y) else 0) := by
    intro j
    rcases lt_trichotomy j i with hj | hj | hj
    · simp [mixSel, hj, hj.ne, hj.not_lt, Sel.yield, Y.len]
    · subst hj; simp [mixSel]
    · simp [mixSel, hj, hj.ne', hj.not_lt, Sel.none_yield]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true, Finset.sum_filter]

/-- Lemma 5.3(a), the lengths. -/
theorem visits_drop (hG : Trim G) {T : ℕ} (hT : ThickLE G T) : ∀ {X : N} (t : PT G X),
    Drops (G := G) T (total t.yield) ((visits t).map fun v => (v.1, total (v.2.yield Y))) (mu G X)
  | X, .node r h kids => by
    classical
    have ih := fun i => visits_drop hG hT (kids i)
    -- the state in which exactly the first k children are finished
    let st : ℕ → ℕ := fun k => letters r.body.flatten +
      ∑ j : Fin r.rank, if j.val < k then mu G (r.child j) else total (kids j).yield
    have step : ∀ i : Fin r.rank, Drops (G := G) T (st i.val)
        (((visits (kids i)).map fun v =>
          (v.1, Sel.keep r h kids (mixSel kids i v.2))).map fun v => (v.1, total (v.2.yield Y)))
        (st (i.val+1)) := by
      intro i
      let R := letters r.body.flatten + ((∑ j ∈ univ.filter (· < i), mu G (r.child j)) +
        ∑ j ∈ univ.filter (i < ·), total (kids j).yield)
      have e1 : st i.val = R + total (kids i).yield := by
        have : ∀ j : Fin r.rank, (if j.val < i.val then mu G (r.child j) else total (kids j).yield) =
            (if j < i then mu G (r.child j) else 0) + (if i < j then total (kids j).yield else 0) +
              (if j = i then total (kids i).yield else 0) := by
          intro j
          rcases lt_trichotomy j i with hj | hj | hj
          · have := Fin.lt_def.mp hj; simp [hj, hj.ne, hj.not_lt]
          · subst hj; simp
          · simp [hj, hj.ne', hj.not_lt, (Fin.lt_def.mp hj).not_lt]
        simp only [st, R, this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true,
          Finset.sum_filter]
        omega
      have e2 : st (i.val+1) = R + mu G (r.child i) := by
        have : ∀ j : Fin r.rank, (if j.val < i.val+1 then mu G (r.child j) else
            total (kids j).yield) =
            (if j < i then mu G (r.child j) else 0) + (if i < j then total (kids j).yield else 0) +
              (if j = i then mu G (r.child i) else 0) := by
          intro j
          rcases lt_trichotomy j i with hj | hj | hj
          · have := Fin.lt_def.mp hj
            simp [hj, hj.ne, hj.not_lt, show j.val < i.val+1 by omega]
          · subst hj; simp
          · have := Fin.lt_def.mp hj
            simp [hj, hj.ne', hj.not_lt, show ¬ j.val < i.val+1 by omega]
        simp only [st, R, this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true,
          Finset.sum_filter]
        omega
      have := (ih i).shift R
      rw [← e1, ← e2, List.map_map] at this
      rw [List.map_map]
      convert this using 1
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, true_and]
      rw [Sel.total_keep, mix_total]
      simp only [R]; omega
    have all : ∀ k (hk : k ≤ r.rank), Drops (G := G) T (st 0)
        ((((List.finRange r.rank).take k).flatMap fun i => (visits (kids i)).map fun v =>
          (v.1, Sel.keep r h kids (mixSel kids i v.2))).map fun v => (v.1, total (v.2.yield Y)))
        (st k) := by
      intro k
      induction k with
      | zero => intro _; exact .nil _
      | succ k ihk =>
        intro hk
        have e : (List.finRange r.rank).take (k+1) =
            (List.finRange r.rank).take k ++ [⟨k, hk⟩] := by
          rw [List.take_succ, List.getElem?_eq_getElem (by simpa using hk)]
          simp
        rw [e, List.flatMap_append, List.map_append]
        refine (ihk (by omega)).append ?_
        simpa using step ⟨k, hk⟩
    have h0 : st 0 = total (PT.node r h kids).yield := by
      rw [PT.yield, total_eval h fun i hi => by
        rw [seqOf_lt _ ⟨i, hi⟩]; exact (kids ⟨i, hi⟩).der.length, Finset.sum_range]
      simp only [seqOf_lt, st, Nat.not_lt_zero, if_false]
    have hr : st r.rank = ruleMu G r := by
      simp only [st, ruleMu, Fin.is_lt, if_true, Finset.sum_range]
    have hall := all r.rank le_rfl
    rw [List.take_of_length_le (by simp), h0, hr] at hall
    rw [visits, List.map_append]
    refine hall.append ?_
    have hm := mu_le_ruleMu hG h
    change Drops T _ [((X, r), total (Y.y X))] _
    rw [Y.len]
    exact .cons (by simp only; omega) hm (ruleMu_le hT h).2 (.nil _)

/-- Lemma 5.3(b): the number of distinct lengths, including the initial one. -/
theorem Drops.values {T a c : ℕ} {l : List ((N × Rule A N) × ℕ)} (h : Drops (G := G) T a l c) :
    c ≤ a ∧ a ≤ c + T * ((insert a (l.map Prod.snd).toFinset).card - 1) ∧
      ∀ b ∈ insert a (l.map Prod.snd).toFinset, b ≤ a := by
  classical
  induction h with
  | nil a => simp
  | @cons a b c x l h h1 h2 _ ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have hba : b ≤ a := by omega
    have e : insert a (((x, b) :: l).map Prod.snd).toFinset =
        insert a (insert b (l.map Prod.snd).toFinset) := by simp
    rw [e]
    refine ⟨by omega, ?_, ?_⟩
    · have hpos : 1 ≤ (insert b (l.map Prod.snd).toFinset).card :=
        Finset.card_pos.mpr ⟨b, mem_insert_self _ _⟩
      rcases Nat.lt_or_ge b a with hlt | hge
      · rw [card_insert_of_not_mem fun hm => by have := i3 a hm; omega]
        have e2 : T * ((insert b (l.map Prod.snd).toFinset).card + 1 - 1) =
            T * ((insert b (l.map Prod.snd).toFinset).card - 1) + T := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpos
          rw [hm, show 1 + m + 1 - 1 = m + 1 by omega, show 1 + m - 1 = m by omega]; ring
        rw [e2]; omega
      · obtain rfl : a = b := by omega
        rw [insert_idem]; exact i2
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact le_rfl
      · exact (i3 d hd).trans hba

/-- Lemma 5.3(b) as printed. -/
theorem savings_count (hG : Trim G) {T : ℕ} (hT : ThickLE G T) {X : N} (t : PT G X) :
    total t.yield ≤ T * ((insert 0 ((visits t).map fun v =>
      total t.yield - total (v.2.yield Y)).toFinset).card) := by
  classical
  have h := visits_drop Y hG hT t
  obtain ⟨h1, h2, h3⟩ := h.values
  have hm := mu_le_thick hG hT X
  set S := insert (total t.yield) (((visits t).map fun v =>
    (v.1, total (v.2.yield Y))).map Prod.snd).toFinset with hS
  have hc : (insert 0 ((visits t).map fun v => total t.yield - total (v.2.yield Y)).toFinset) =
      S.image fun b => total t.yield - b := by
    ext b
    simp only [hS, mem_insert, List.mem_toFinset, List.mem_map, mem_image]
    constructor
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨_, Or.inl rfl, Nat.sub_self _⟩
      · exact ⟨_, Or.inr ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, rfl | ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      · exact Or.inl (Nat.sub_self _)
      · exact Or.inr ⟨v, hv, rfl⟩
  have hinj : (S.image fun b => total t.yield - b).card = S.card := by
    refine card_image_of_injOn fun a ha b hb hab => ?_
    have ha := h3 a ha
    have hb := h3 b hb
    simp only at hab
    omega
  rw [hc, hinj]
  have hpos : 1 ≤ S.card := card_pos.mpr ⟨_, mem_insert_self _ _⟩
  obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le hpos
  rw [hm'] at h2 ⊢
  have e : T * (1+m) = T + T*(1+m-1) := by rw [show 1+m-1 = m by omega]; ring
  omega

/-- Lemma 5.3(c), and the number of reset subtrees: at most r·H of them, with at most H·τ
letters, where H bounds the height. -/
theorem visits_inserted (hG : Trim G) {T R : ℕ} (hT : ThickLE G T)
    (hR : ∀ X r, (X, r) ∈ G.rules → r.rank ≤ R) (hR1 : 1 ≤ R) : ∀ {X : N} (t : PT G X),
    ∀ v ∈ visits t, v.2.inserted ≤ t.height * T ∧ v.2.count ≤ R * t.height
  | X, .node r h kids => by
    classical
    intro v hv
    rw [visits, List.mem_append] at hv
    have hrT : ruleMu G r ≤ T := (ruleMu_le hT h).2
    have hrR := hR _ _ h
    rcases hv with hv | hv
    · obtain ⟨i, _, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      obtain ⟨h1, h2⟩ := visits_inserted hG hT hR hR1 (kids i) u hu
      have hh : (kids i).height + 1 ≤ (PT.node r h kids).height := by
        rw [PT.height, add_comm]
        exact Nat.add_le_add_left (Finset.le_sup (f := fun i => (kids i).height) (mem_univ i)) 1
      constructor
      · have e : ∀ j, (mixSel kids i u.2 j).inserted ≤
            mu G (r.child j) + if j = i then u.2.inserted else 0 := by
          intro j
          rcases lt_trichotomy j i with hj | hj | hj
          · simp [mixSel, hj, hj.ne, Sel.inserted]
          · subst hj; simp [mixSel]
          · simp [mixSel, hj.ne', hj.not_lt, Sel.none_inserted]
        have hs := Finset.sum_le_sum fun j (_ : j ∈ univ) => e j
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (mem_univ i)] at hs
        have hm : ∑ j : Fin r.rank, mu G (r.child j) ≤ T := by
          unfold ruleMu at hrT; rw [Finset.sum_range] at hrT; omega
        have hk := Nat.mul_le_mul_right T hh
        rw [Nat.succ_mul] at hk
        simp only [Sel.inserted]
        omega
      · have e : ∀ j, (mixSel kids i u.2 j).count ≤
            (if j = i then 0 else 1) + if j = i then u.2.count else 0 := by
          intro j
          rcases lt_trichotomy j i with hj | hj | hj
          · simp [mixSel, hj, hj.ne, Sel.count]
          · subst hj; simp [mixSel]
          · simp [mixSel, hj.ne', hj.not_lt, Sel.none_count]
        have hs := Finset.sum_le_sum fun j (_ : j ∈ univ) => e j
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (mem_univ i)] at hs
        have hm : ∑ j : Fin r.rank, (if j = i then 0 else 1) ≤ R := by
          refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => by split_ifs <;> simp).trans ?_
          simpa using hrR
        have hk := Nat.mul_le_mul_left R hh
        rw [Nat.mul_succ] at hk
        simp only [Sel.count]
        omega
    · rw [List.mem_singleton.mp hv]
      have hpos : 1 ≤ (PT.node r h kids).height := by rw [PT.height]; omega
      constructor
      · simp only [Sel.inserted]
        exact ((mu_le_ruleMu hG h).trans hrT).trans (Nat.le_mul_of_pos_left _ hpos)
      · simp only [Sel.count]
        exact Nat.mul_le_mul hR1 hpos

/-! ### Selections as edits -/

/-- A selection replaces, in all components together, at most f words for each reset
subtree, and inserts the letters of the fixed yields. -/
theorem Sel.edits {f : ℕ} (hF : ∀ X, G.fan X ≤ f) : ∀ {X : N} {t : PT G X} (s : Sel t),
    EdT (f * s.count) s.inserted t.yield (s.yield Y)
  | X, t, .reset _ => by
    have hl := t.der.length
    refine ⟨fun _ => 1, fun j => (comp (Y.y X) j).length, fun j => Ed.whole _ _, ?_, ?_⟩
    · simp [Sel.count, hl, hF X]
    · rw [hl, ← (Y.der X).length, sum_comp_length, Y.len]; exact le_rfl
  | X, _, .keep r h kids s => by
    classical
    have ih := fun i => (s i).edits hF
    choose κ b h1 h2 h3 using ih
    let K : ℕ × ℕ → ℕ := fun p => if hp : p.1 < r.rank then κ ⟨p.1, hp⟩ p.2 else 0
    let B : ℕ × ℕ → ℕ := fun p => if hp : p.1 < r.rank then b ⟨p.1, hp⟩ p.2 else 0
    have hE := EdT_rows (κ := K) (b := B) (ys := seqOf fun i => (kids i).yield)
      (zs := seqOf fun i => (s i).yield Y) r.body fun p hp => by
        have hp := G.bound _ _ h p hp
        simp only [K, B, hp, dif_pos]
        rw [seqOf_lt _ ⟨p.1, hp⟩, seqOf_lt _ ⟨p.1, hp⟩]
        exact h1 ⟨p.1, hp⟩ p.2
    have hsum : ∀ (F : ℕ × ℕ → ℕ) (g : Fin r.rank → ℕ → ℕ),
        (∀ (i : Fin r.rank) j, F (i.val, j) = g i j) →
        ((vars r.body.flatten).map F).sum =
          ∑ i, ∑ j ∈ range (kids i).yield.length, g i j := by
      intro F g hFg
      rw [sum_by_child _ r.rank _ (G.bound _ _ h), Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [G.ordered _ _ h i.val i.isLt, List.map_map, (kids i).der.length, ← sum_list_range]
      congr 1
      exact List.map_congr_left fun j _ => hFg i j
    obtain ⟨k', b', e1, e2, e3⟩ := hE
    refine ⟨k', b', e1, e2.trans ?_, e3.trans ?_⟩
    · rw [hsum K κ fun i j => by simp [K], Sel.count, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => h2 i
    · rw [hsum B b fun i j => by simp [B], Sel.inserted]
      exact Finset.sum_le_sum fun i _ => h3 i

end P13.General
