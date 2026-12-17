import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup

/-! Depth-first search of finite adjacency lists. The operational model
uses an indexed mark bit per vertex. A root or adjacency entry is
checked once when scanned. Finsets denote the mark bits extensionally;
the time bound does not charge proof-level Finset operations or copying
a finished trace. Finished vertices are emitted in constant time. -/

namespace P11.GraphDFS

open Relation
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def Arc (adj : V → List V) (p q : V) : Prop := q ∈ adj p

/-- Scan a list of unprocessed roots/edges. For a fresh vertex, mark
before traversing its row, emit on exit, and continue with the tail.
The list index is the chronological exit trace, not an instruction to
concatenate lists at runtime. The cost counts indexed mark reads and
writes, adjacency-list instructions, emissions and control steps. -/
inductive Run (adj : V → List V) :
    Finset V → List V → Finset V → List V → ℕ → Prop
  | stop (s) : Run adj s [] s [] 1
  | skip {s p todo t out k} : p ∈ s → Run adj s todo t out k →
      Run adj s (p::todo) t out (k+2)
  | visit {s p todo mid t left right k m} : p ∉ s →
      Run adj (insert p s) (adj p) mid left k →
      Run adj mid todo t right m →
      Run adj s (p::todo) t (left ++ p::right) (k+m+5)

variable {adj : V → List V} {s t : Finset V} {todo out : List V} {k : ℕ}

theorem Run.monotone (h : Run adj s todo t out k) : s ⊆ t := by
  induction h with
  | stop => exact Finset.Subset.refl _
  | skip _ _ ih => exact ih
  | visit _ _ _ ihj ihr => exact (Finset.subset_insert _ _).trans (ihj.trans ihr)

theorem Run.seeds (h : Run adj s todo t out k) (p : V) (hp : p ∈ todo) : p ∈ t := by
  induction h with
  | stop => simp at hp
  | skip hv h ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.monotone hv
    · exact ih hp
  | visit _ hj hr _ ihr =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr.monotone (hj.monotone (Finset.mem_insert_self ..))
    · exact ihr hp

theorem Run.mem_out (h : Run adj s todo t out k) (p : V) : p ∈ out ↔ p ∈ t ∧ p ∉ s := by
  induction h with
  | stop => simp
  | skip _ _ ih => exact ih
  | @visit s v todo mid t left right k m hv hl hr ihl ihr =>
    simp only [List.mem_append,List.mem_cons,ihl,ihr,Finset.mem_insert]
    by_cases hpv : p=v
    · subst v
      have hm := hl.monotone (Finset.mem_insert_self p s)
      simp [hv,hr.monotone hm]
    · by_cases hs : p ∈ s
      · have hm := hl.monotone (Finset.mem_insert_of_mem hs : p ∈ insert v s)
        simp [hpv,hs,hm]
      · by_cases hm : p ∈ mid
        · simp [hpv,hs,hm,hr.monotone hm]
        · simp [hpv,hs,hm]

theorem Run.nodup (h : Run adj s todo t out k) : out.Nodup := by
  induction h with
  | stop => exact List.nodup_nil
  | skip _ _ ih => exact ih
  | @visit s v todo mid t left right k m _ hl hr ihl ihr =>
    have hvM := hl.monotone (Finset.mem_insert_self v s)
    refine List.nodup_append.mpr ⟨ihl,List.nodup_cons.mpr ⟨?_,ihr⟩,?_⟩
    · exact fun hv => ((hr.mem_out _).mp hv).2 hvM
    · intro p hp hq
      obtain ⟨hpM,hpn⟩ := (hl.mem_out _).mp hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hpn (Finset.mem_insert_self ..)
      · exact ((hr.mem_out _).mp hq).2 hpM

theorem Run.closed (h : Run adj s todo t out k)
    {p q : V} (hp : p ∈ t) (hn : p ∉ s) (ha : Arc adj p q) : q ∈ t := by
  induction h with
  | stop => exact (hn hp).elim
  | skip _ _ ih => exact ih hp hn
  | @visit s v todo mid t left right k m _ hl hr ihl ihr =>
    by_cases hm : p ∈ mid
    · by_cases he : p = v
      · subst p
        exact hr.monotone (hl.seeds q ha)
      · exact hr.monotone (ihl hm (by simp [he,hn]) )
    · exact ihr hp hm

theorem Run.from_seed (h : Run adj s todo t out k) {p : V} (hp : p ∈ t) :
    p ∈ s ∨ ∃ q ∈ todo, ReflTransGen (Arc adj) q p := by
  induction h with
  | stop => exact Or.inl hp
  | skip _ _ ih =>
    exact (ih hp).imp_right (fun ⟨q,hq,hr⟩ => ⟨q,List.mem_cons_of_mem _ hq,hr⟩)
  | @visit s v todo mid t left right k m _ hl hr ihl ihr =>
    rcases ihr hp with hm | ⟨q,hq,hp⟩
    · rcases ihl hm with hb | ⟨q,hq,hp⟩
      · rcases Finset.mem_insert.mp hb with rfl | hs
        · exact Or.inr ⟨p,List.mem_cons_self ..,ReflTransGen.refl⟩
        · exact Or.inl hs
      · exact Or.inr ⟨v,List.mem_cons_self ..,ReflTransGen.head hq hp⟩
    · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,hp⟩

/-- Complete multi-source reachability when no bits are initially set. -/
theorem Run.reachable (h : Run adj ∅ todo t out k) (p : V) :
    p ∈ t ↔ ∃ q ∈ todo, ReflTransGen (Arc adj) q p := by
  constructor
  · intro hp
    exact (h.from_seed hp).resolve_left (Finset.not_mem_empty _)
  · rintro ⟨q,hq,hp⟩
    induction hp with
    | refl => exact h.seeds _ hq
    | tail _ he ih => exact h.closed ih (Finset.not_mem_empty _) he

/-- Paths whose vertices were not marked at entry are exhausted on
return. This is the closure invariant needed by the SCC first pass. -/
theorem Run.restrict_reachable (h : Run adj s todo t out k) {p q : V}
    (hp : p ∈ t)
    (hq : ReflTransGen (fun x y => x ∉ s ∧ Arc adj x y) p q) : q ∈ t := by
  induction hq with
  | refl => exact hp
  | tail _ he ih => exact h.closed ih he.1 he.2

theorem Run.cost_exact (h : Run adj s todo t out k) :
    k = 1+2*todo.length+(out.map (fun p => 2*(adj p).length+4)).sum := by
  induction h with
  | stop => rfl
  | skip _ _ ih =>
    rw [ih,List.length_cons,Nat.mul_succ]
    omega
  | visit _ _ _ ihj ihr =>
    simp only [ihj,ihr,List.length_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      Nat.mul_succ]
    omega

section Finite

variable [Fintype V]

theorem Run.exists_on (adj : V → List V) (s : Finset V) (todo : List V) :
    ∃ t out k, Run adj s todo t out k := by
  have aux (n : ℕ) : ∀ (s : Finset V), Fintype.card V - s.card ≤ n →
      ∀ todo, ∃ t out k, Run adj s todo t out k := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs todo
      induction todo generalizing s with
      | nil => exact ⟨s,[],1,.stop _⟩
      | cons p todo ihTodo =>
        by_cases hv : p ∈ s
        · obtain ⟨t,out,k,h⟩ := ihTodo s hs
          exact ⟨t,out,k+2,.skip hv h⟩
        · have hc := Finset.card_insert_of_not_mem hv
          have hb := Finset.card_le_univ (insert p s)
          have hlt : Fintype.card V - (insert p s).card < n := by omega
          obtain ⟨mid,left,k,hj⟩ := ih _ hlt _ le_rfl (adj p)
          have hm := Finset.card_le_card ((Finset.subset_insert p s).trans hj.monotone)
          obtain ⟨t,right,m,hr⟩ := ihTodo mid (by omega)
          exact ⟨t,left ++ p::right,k+m+5,.visit hv hj hr⟩
  exact aux _ s le_rfl todo

theorem Run.cost_bound (h : Run adj s todo t out k) :
    k ≤ 1+2*todo.length+2*(∑ p : V, (adj p).length)+4*Fintype.card V := by
  rw [h.cost_exact]
  have hs : (out.map (fun p => 2*(adj p).length+4)).sum ≤
      ∑ p : V, (2*(adj p).length+4) := by
    rw [← List.sum_toFinset (f := fun p => 2*(adj p).length+4) h.nodup]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hs
  omega

end Finite

end P11.GraphDFS
