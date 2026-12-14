import P13.IntervalMergeNativeSymbols
import P13.IntervalMergeTuples

/-! One native MCFG rule after parent interval coarsening. Child
partitions are produced by the scanner, and the numbered variables
satisfy the exact native linearity, order and non-adjacency predicates. -/
namespace P13.IntervalMerge.Native

open P13.MCFG
variable {A : Type*} {r d : ℕ} {fan : Fin r→ℕ}

def inputRows (u : Rule A d fan) : List (List (Atom A (Fin r) ℕ)) :=
  (List.ofFn u.body).map (List.map encode)

theorem input_flatten (u : Rule A d fan) :
    (inputRows u).flatten=(List.ofFn u.body).flatten.map encode := by
  have he (ys : List (List (Symbol A fan))) :
      (ys.map (List.map encode)).flatten=ys.flatten.map encode := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  exact he _

theorem input_nonempty_rows (u : Rule A d fan) :
    ∀ x∈inputRows u,x≠[] := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact fun he => u.positive i (List.map_eq_nil_iff.mp he)

def runs (u : Rule A d fan) (b : Cuts d) : List (List (Run A (Fin r) ℕ)) :=
  mergeRows (widthOf b) (inputRows u)

def numbered (u : Rule A d fan) (b : Cuts d) :=
  numberRows (fun _ => 0) (runs u b)

def childFan (u : Rule A d fan) (b : Cuts d) (j : Fin r) :=
  (runGroups j (runs u b).flatten).length

theorem runs_original_indices (u : Rule A d fan) (b : Cuts d) (hd : 0<d) (ho : u.Ordered) (j : Fin r) :
    (runGroups j (runs u b).flatten).flatten=List.range (fan j) := by
  have hn : (widthOf b).sum=(inputRows u).length := by
    rw [widthOf_sum b hd,inputRows,List.length_map,List.length_ofFn]
  rw [← atomIndices_expand,runs,mergeRows_expand _ _ hn,input_flatten,ordered_encoding u ho]

theorem childFan_pos (u : Rule A d fan) (b : Cuts d) (hd : 0<d) (ho : u.Ordered)
    (hf : ∀ j,0<fan j) (j : Fin r) : 0<childFan u b j := by
  apply List.length_pos_iff.mpr
  intro he
  have hh := runs_original_indices u b hd ho j
  rw [he,List.flatten_nil] at hh
  have hL := congrArg List.length hh
  rw [List.length_nil,List.length_range] at hL
  exact (Nat.ne_of_gt (hf j)) hL.symm

theorem childCuts_exist (u : Rule A d fan) (b : Cuts d) (hd : 0<d) (ho : u.Ordered)
    (hf : ∀ j,0<fan j) (j : Fin r) :
    ∃ c : Cuts (fan j),project (widthOf c) (List.range (fan j))=runGroups j (runs u b).flatten := by
  have hn : (widthOf b).sum=(inputRows u).length := by
    rw [widthOf_sum b hd,inputRows,List.length_map,List.length_ofFn]
  have hh := child_partition (widthOf b) (inputRows u) hn j (fan j) (hf j)
    (by rw [input_flatten,ordered_encoding u ho,List.length_range])
  simpa only [runs,input_flatten,ordered_encoding u ho] using hh

noncomputable def childCuts (u : Rule A d fan) (b : Cuts d) (hd : 0<d) (ho : u.Ordered)
    (hf : ∀ j,0<fan j) (j : Fin r) : Cuts (fan j) :=
  (childCuts_exist u b hd ho hf j).choose

theorem childCuts_spec (u : Rule A d fan) (b : Cuts d) (hd : 0<d) (ho : u.Ordered)
    (hf : ∀ j,0<fan j) (j : Fin r) :
    project (widthOf (childCuts u b hd ho hf j)) (List.range (fan j))=runGroups j (runs u b).flatten :=
  (childCuts_exist u b hd ho hf j).choose_spec

theorem childCuts_fan (u : Rule A d fan) (b : Cuts d) (hd : 0<d) (ho : u.Ordered)
    (hf : ∀ j,0<fan j) (j : Fin r) :
    fanOf (childCuts u b hd ho hf j)=childFan u b j := by
  have hh := congrArg List.length (childCuts_spec u b hd ho hf j)
  rwa [project_length] at hh

theorem numberRows_length (c : Fin r→ℕ) (ps : List (List (Run A (Fin r) ℕ))) :
    (numberRows c ps).length=ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => simp [numberRows,ih]

theorem numbered_length (u : Rule A d fan) (b : Cuts d) : (numbered u b).length=fanOf b := by
  rw [numbered,numberRows_length,runs,mergeRows_length]
  rfl

theorem numberRows_each (ps : List (List (Run A (Fin r) ℕ))) (c : Fin r→ℕ)
    {z : List (Atom A (Fin r) ℕ)} (hz : z∈numberRows c ps) :
    ∃ q∈ps,∃ c',z=number c' q := by
  induction ps generalizing c with
  | nil => simp [numberRows] at hz
  | cons p ps ih =>
    rcases List.mem_cons.mp hz with rfl|hr
    · exact ⟨p,List.mem_cons_self,c,rfl⟩
    · obtain ⟨q,hq,c',he⟩ := ih (advance c p) hr
      exact ⟨q,List.mem_cons_of_mem _ hq,c',he⟩

theorem numbered_valid (u : Rule A d fan) (b : Cuts d) :
    ∀ a∈(numbered u b).flatten,valid (childFan u b) a :=
  range_implies_valid (fun j => numberRows_ordered j (runs u b))

def nativeBody (u : Rule A d fan) (b : Cuts d) (h : ∀ j,0<childFan u b j)
    (i : Fin (fanOf b)) : List (Symbol A (childFan u b)) :=
  ((numbered u b)[i.val]'((numbered_length u b).symm ▸ i.isLt)).map (decode h)

theorem nativeBody_rows (u : Rule A d fan) (b : Cuts d) (h : ∀ j,0<childFan u b j) :
    List.ofFn (nativeBody u b h)=(numbered u b).map (List.map (decode h)) := by
  apply List.ext_getElem
  · simp [numbered_length]
  · intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_map]
    rfl

theorem nativeBody_flat (u : Rule A d fan) (b : Cuts d) (h : ∀ j,0<childFan u b j) :
    (List.ofFn (nativeBody u b h)).flatten=(numbered u b).flatten.map (decode h) := by
  have he (ps : List (List (Atom A (Fin r) ℕ))) :
      (ps.map (List.map (decode h))).flatten=ps.flatten.map (decode h) := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  rw [nativeBody_rows,he]

theorem nativeBody_nonempty (u : Rule A d fan) (b : Cuts d) (hd : 0<d)
    (h : ∀ j,0<childFan u b j) (i : Fin (fanOf b)) : nativeBody u b h i≠[] := by
  let y := (numbered u b)[i.val]'((numbered_length u b).symm ▸ i.isLt)
  have hy : y ∈ numbered u b := List.getElem_mem _
  obtain ⟨q,hq,c,he⟩ := numberRows_each (runs u b) _ hy
  intro ho
  have hn : (number c q).length=0 := by
    have hn : y=[] := List.map_eq_nil_iff.mp ho
    rw [←he,hn]
    rfl
  rw [number_len] at hn
  have hRows : (widthOf b).sum=(inputRows u).length := by
    rw [widthOf_sum b hd,inputRows,List.length_map,List.length_ofFn]
  exact mergeRows_output_nonempty (widthOf b) (inputRows u) hRows (widthOf_pos b)
    (input_nonempty_rows u) q hq (List.length_eq_zero_iff.mp hn)

theorem apart_tail {x : Option (Fin r)} {xs : List (Option (Fin r))} (h : apart (x::xs)) : apart xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

theorem apart_adjacent (p q : List (Option (Fin r))) (j k : Fin r)
    (h : apart (p++[some j,some k]++q)) : j≠k := by
  induction p with
  | nil =>
    intro he
    subst k
    exact h.1 j rfl rfl
  | cons a p ih => exact ih (apart_tail h)

theorem numberTags_decode (hFan : ∀ j,0<fan j) (xs : List (Atom A (Fin r) ℕ)) :
    (xs.map (decode hFan)).map (fun x => x.elim (fun _ => none) (fun v => some v.1))=
      numberTags xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with a|⟨j,n⟩ <;> simp [decode,numberTags,← ih,List.map_map,Function.comp_def]

noncomputable def nativeRule (u : Rule A d fan) (b : Cuts d) (hd : 0<d)
    (ho : u.Ordered) (hf : ∀ j,0<fan j) : Rule A (fanOf b) (childFan u b) where
  body := nativeBody u b (childFan_pos u b hd ho hf)
  positive := nativeBody_nonempty u b hd _
  linear := by
    rw [nativeBody_flat]
    exact ordered_linear (fun j => decode_ordered _ (numbered_valid u b)
      (fun k => numberRows_ordered k (runs u b)) j)

theorem nativeRule_ordered (u : Rule A d fan) (b : Cuts d) (hd : 0<d)
    (ho : u.Ordered) (hf : ∀ j,0<fan j) : (nativeRule u b hd ho hf).Ordered := by
  intro j
  rw [show (nativeRule u b hd ho hf).body=nativeBody u b (childFan_pos u b hd ho hf) from rfl,
    nativeBody_flat]
  exact decode_ordered _ (numbered_valid u b) (fun k => numberRows_ordered k (runs u b)) j

theorem nativeRule_separated (u : Rule A d fan) (b : Cuts d) (hd : 0<d)
    (ho : u.Ordered) (hf : ∀ j,0<fan j) : (nativeRule u b hd ho hf).NonAdjacent := by
  intro i p q v w he
  let row := (numbered u b)[i.val]'((numbered_length u b).symm ▸ i.isLt)
  obtain ⟨l,hl,c,hC⟩ := numberRows_each (runs u b) _ (show row∈numbered u b from List.getElem_mem _)
  have hAp : apart (numberTags row) := hC.symm ▸ numbered_separated c l (mergeRows_separated _ _ l hl)
  change row.map (decode (childFan_pos u b hd ho hf))=p++[.inr v,.inr w]++q at he
  have ht := congrArg (List.map (fun x : Symbol A (childFan u b) =>
    x.elim (fun _ => none) (fun v => some v.1))) he
  rw [numberTags_decode,List.map_append,List.map_append] at ht
  exact apart_adjacent _ _ v.1 w.1 (ht ▸ hAp)

end P13.IntervalMerge.Native
