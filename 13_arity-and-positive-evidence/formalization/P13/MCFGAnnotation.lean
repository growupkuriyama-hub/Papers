import P13.MCFGRun
import Mathlib.Data.List.FinRange

/-! One endpoint annotation for all occurrences of a rule. Linearity
is what lets all row traces define a single child-endpoint function. -/
namespace P13.MCFG

variable {A Q : Type*} {rank d : ℕ} {arity : Fin rank → ℕ}

theorem enumerate_mem (v : Var arity) : v∈enumerate arity := by
  rcases v with ⟨i,j⟩
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

theorem enumerate_nodup (arity : Fin rank → ℕ) : (enumerate arity).Nodup := by
  unfold enumerate
  apply List.nodup_flatten.mpr
  constructor
  · intro row hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    apply List.nodup_ofFn_ofInjective
    intro a b hab
    exact eq_of_heq (Sigma.mk.inj hab).2
  · rw [List.pairwise_ofFn]
    intro i j hij
    rw [List.disjoint_left]
    intro v hi hj
    obtain ⟨a,ha⟩ := List.mem_ofFn.mp hi
    obtain ⟨b,hb⟩ := List.mem_ofFn.mp hj
    exact hij.ne ((congrArg Sigma.fst ha).trans (congrArg Sigma.fst hb).symm)

private theorem readVars_append (p q : List (Symbol A arity)) :
    readVars (p++q)=readVars p++readVars q := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    cases h <;> simp only [List.cons_append,readVars,ih]

private theorem readVars_flatten (rs : List (List (Symbol A arity))) :
    readVars rs.flatten=(rs.map readVars).flatten := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatten_cons,List.map_cons,readVars_append,ih]

private theorem flatten_map {X Y : Type*} (f : X → Y) (rs : List (List X)) :
    rs.flatten.map f=(rs.map (List.map f)).flatten := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatten_cons,List.map_append,List.map_cons,ih]

private theorem same_by_key {X Y : Type*} {ts : List (X×Y)}
    (h : (ts.map Prod.fst).Nodup) {a b : X×Y}
    (ha : a∈ts) (hb : b∈ts) (he : a.1=b.1) : a=b := by
  induction ts with
  | nil => simp at ha
  | cons z ts ih =>
    have hn := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with haz | haTail
    · rcases List.mem_cons.mp hb with hbz | hbTail
      · exact haz.trans hbz.symm
      · exact (hn.1 (List.mem_map.mpr ⟨b,hbTail,he.symm.trans (congrArg Prod.fst haz)⟩)).elim
    · rcases List.mem_cons.mp hb with hbz | hbTail
      · exact (hn.1 (List.mem_map.mpr ⟨a,haTail,he.trans (congrArg Prod.fst hbz)⟩)).elim
      · exact ih hn.2 haTail hbTail

theorem Rule.annotation_iff (r : Rule A d arity)
    (edge : Q → A → Q → Prop) (xs : (i : Fin rank) → Tuple A (arity i))
    (outer : Fin d → Q×Q) :
    (∀ i, Path edge (outer i).1 (r.eval xs i).val.toList (outer i).2) ↔
      ∃ jump : Var arity → Q×Q,
        (∀ i, LocalRun edge jump (outer i).1 (r.body i) (outer i).2) ∧
        ∀ v, Path edge (jump v).1 (xs v.1 v.2).val.toList (jump v).2 := by
  classical
  constructor
  · intro h
    have hex (i : Fin d) := trace_exists xs (r.body i) (h i)
    choose tags htrace using hex
    let pool := (List.ofFn tags).flatten
    have hk : pool.map Prod.fst=readVars (List.ofFn r.body).flatten := by
      have he : (fun i => (tags i).map Prod.fst) = (fun i => readVars (r.body i)) :=
        funext fun i => (htrace i).keys
      simp only [pool,flatten_map,readVars_flatten,List.map_ofFn,Function.comp_def,he]
    have hnodup : (pool.map Prod.fst).Nodup := by
      rw [hk,r.linear.nodup_iff]
      exact enumerate_nodup _
    have hm (v : Var arity) : v ∈ pool.map Prod.fst := by
      rw [hk,r.linear.mem_iff]
      exact enumerate_mem v
    have hexTag (v : Var arity) : ∃ t : Tag Q arity, t∈pool ∧ t.1=v := List.mem_map.mp (hm v)
    choose assigned hassigned hkey using hexTag
    let jump (v : Var arity) := (assigned v).2
    have compatible (tag : Tag Q arity) (ht : tag∈pool) : jump tag.1=tag.2 := by
      exact congrArg Prod.snd (same_by_key hnodup (hassigned tag.1) ht (hkey tag.1))
    have row_mem (i : Fin d) {tag : Tag Q arity} (ht : tag∈tags i) : tag∈pool :=
      List.mem_flatten.mpr ⟨tags i,List.mem_ofFn.mpr ⟨i,rfl⟩,ht⟩
    refine ⟨jump,fun i => (htrace i).toLocal jump (fun t ht => compatible t (row_mem i ht)),?_⟩
    intro v
    obtain ⟨row,hrow,hmem⟩ := List.mem_flatten.mp (hassigned v)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    have hp := (htrace i).child_path hmem
    have hv : (assigned v).1=v := hkey v
    let childWord (j : Var arity) := (xs j.1 j.2).val.toList
    change Path edge (assigned v).2.1 (childWord (assigned v).1) (assigned v).2.2 at hp
    rw [congrArg childWord hv] at hp
    exact hp
  · rintro ⟨jump,localRows,children⟩ i
    exact (localRows i).splice xs children

end P13.MCFG
