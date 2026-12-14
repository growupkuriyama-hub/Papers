import P13.TemplateValidation
import P13.MeteredQueryEquality

/-! The exact ordered-variable scans already certify linearity.
Charging those scans avoids hiding a general permutation test in the
candidate loop. Nonadjacency examines only adjacent symbols in a row. -/
namespace P13.MCFG.TemplateValidation.Metered

open P11.WordWork P13.MCFG.QueryChart
variable {A : Type*} {r d : ℕ} {fan : Fin r→ℕ}

private def branch (i : Fin r) : List (Var fan) :=
  List.ofFn (fun j : Fin (fan i) => (⟨i,j⟩ : Var fan))

private def selected (i : Fin r) (x : Var fan) : Bool := decide (x.1=i)

private theorem branch_filter (i j : Fin r) :
    (branch (fan:=fan) j).filter (selected i)=if j=i then branch j else [] := by
  by_cases h : j=i
  · rw [if_pos h]
    apply List.filter_eq_self.mpr
    intro v hv
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hv
    exact decide_eq_true h
  · rw [if_neg h]
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hv
    simpa [selected] using h

private theorem select_flat (i : Fin r) (is : List (Fin r)) (hn : is.Nodup) :
    ((is.map (branch (fan:=fan))).flatten).filter (selected i) =
      if i∈is then branch i else [] := by
  induction is with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons,List.flatten_cons,List.filter_append,branch_filter,ih hn.2]
    by_cases h : x=i
    · subst x
      simp [hn.1]
    · by_cases hz : i∈xs <;> simp [h,Ne.symm h,hz]

theorem order_implies_linear (rows : Fin d→List (Symbol A fan))
    (h : ∀ i : Fin r,(readVars (List.ofFn rows).flatten).filter (selected i)=branch i) :
    (readVars (List.ofFn rows).flatten).Perm (enumerate fan) := by
  rw [List.perm_iff_count]
  intro v
  have hSelect : (selected v.1 v)=true := by simp [selected]
  rw [←List.count_filter (l:=readVars (List.ofFn rows).flatten) hSelect,h v.1,
    ←List.count_filter (l:=enumerate fan) hSelect]
  have hf := select_flat (fan:=fan) v.1 (List.finRange r) (List.nodup_finRange r)
  rw [if_pos (List.mem_finRange v.1)] at hf
  have hE : ((List.finRange r).map (branch (fan:=fan))).flatten=enumerate fan := by
    unfold enumerate
    rw [List.ofFn_eq_map]
    rfl
  rw [hE] at hf
  exact (congrArg (List.count v) hf).symm

def childCheck (vs : List (Var fan)) (i : Fin r) : Work Bool :=
  let u := P11.WordWork.filter (fun v => eqAtom v.1 i) vs
  let q := eqList eqAtom u.value (branch i)
  ⟨q.value,u.steps+q.steps+fan i+1⟩

theorem childCheck_exact (vs : List (Var fan)) (i : Fin r) :
    (childCheck vs i).value=true ↔ vs.filter (selected i)=branch i := by
  unfold childCheck
  dsimp only
  rw [eqList_exact (T:=Var fan) eqAtom (fun x y => Iff.of_eq decide_eq_true_eq),filter_value]
  rfl

theorem childCheck_steps (vs : List (Var fan)) (i : Fin r) :
    (childCheck vs i).steps≤3+4*vs.length+fan i := by
  let u := P11.WordWork.filter (fun v : Var fan => eqAtom v.1 i) vs
  have hu := filter_steps (fun v : Var fan => eqAtom v.1 i) vs 1 (fun _ _ => le_rfl)
  have hL : u.value.length≤vs.length := by
    change (P11.WordWork.filter _ vs).value.length≤_
    rw [filter_value]
    exact List.length_filter_le ..
  have hQ := eqList_steps (T:=Var fan) eqAtom (xs:=u.value) (ys:=branch i) 1 (fun _ _ _ _ => le_rfl)
  change u.steps≤1+vs.length*(1+1) at hu
  change u.steps+(eqList eqAtom u.value (branch i)).steps+fan i+1≤_
  omega

def positiveAndSeparated (row : List (Symbol A fan)) : Work Bool :=
  ⟨!row.isEmpty && separated row,row.length+2⟩

theorem positiveAndSeparated_exact (row : List (Symbol A fan)) :
    (positiveAndSeparated row).value=true ↔ row≠[] ∧ row.Chain' AdjacentOK := by
  cases row <;> simp [positiveAndSeparated,separated_iff]

def rowCheck (rows : Fin d→List (Symbol A fan)) : Work Bool :=
  let flat := (List.ofFn rows).flatten
  let vs := readVars flat
  let ct := all (childCheck vs) (List.finRange r)
  let ps := all (fun i => positiveAndSeparated (rows i)) (List.finRange d)
  ⟨ct.value && ps.value,3+d+r+2*flat.length+ct.steps+ps.steps⟩

theorem rowCheck_spec (rows : Fin d→List (Symbol A fan)) :
    (rowCheck rows).value=true ↔
      (∀ i,rows i≠[] ∧ (rows i).Chain' AdjacentOK) ∧
        ∀ i,(readVars (List.ofFn rows).flatten).filter (selected i)=branch i := by
  simp only [rowCheck,Bool.and_eq_true,all_spec,List.mem_finRange,forall_true_left,
    childCheck_exact,positiveAndSeparated_exact]
  exact and_comm

def validateWork (rows : Fin d→List (Symbol A fan)) :
    Work (Option {p : Rule A d fan // p.Ordered ∧ p.NonAdjacent}) :=
  let z := rowCheck rows
  ⟨if h : z.value=true then
      let e := (rowCheck_spec rows).mp h
      let p : Rule A d fan := ⟨rows,fun i => (e.1 i).1,order_implies_linear rows e.2⟩
      some ⟨p,e.2,(nonAdjacent_iff p).mpr (fun i => (e.1 i).2)⟩
    else none,z.steps+1⟩

theorem validateWork_exact [DecidableEq A] (rows : Fin d→List (Symbol A fan)) :
    (validateWork rows).value=TemplateValidation.validate rows := by
  unfold validateWork
  dsimp only
  split
  · rename_i h
    have he := (rowCheck_spec rows).mp h
    change some _=_
    rw [←TemplateValidation.validate_complete (⟨⟨rows,fun i => (he.1 i).1,
      order_implies_linear rows he.2⟩,he.2,(nonAdjacent_iff _).mpr (fun i => (he.1 i).2)⟩)]
  · rename_i h
    cases hv : TemplateValidation.validate rows with
    | none => rfl
    | some p =>
      have hp := TemplateValidation.validate_sound hv
      have hv' : (rowCheck rows).value=true := by
        rw [←hp,rowCheck_spec]
        exact ⟨fun i => ⟨p.val.positive i,(nonAdjacent_iff p.val).mp p.property.2 i⟩,p.property.1⟩
      exact (h hv').elim

private theorem readVars_len (w : List (Symbol A fan)) : (readVars w).length≤w.length := by
  induction w with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases x <;> simp only [List.length_cons,readVars] <;> omega

def validationBudget (d r F L : ℕ) :=
  6+d+r+2*L+r*(4+4*L+F)+d*(L+3)

theorem validateWork_steps (rows : Fin d→List (Symbol A fan)) (F L : ℕ)
    (hF : ∀ j,fan j≤F) (hL : (List.ofFn rows).flatten.length≤L) :
    (validateWork rows).steps≤validationBudget d r F L := by
  let flat := (List.ofFn rows).flatten
  let vs := readVars flat
  let ct := all (childCheck vs) (List.finRange r)
  let ps := all (fun i => positiveAndSeparated (rows i)) (List.finRange d)
  have hv : vs.length≤L := (readVars_len flat).trans hL
  have hc : ct.steps≤1+r*(4+4*L+F) := by
    have h := all_steps (childCheck vs) (List.finRange r) (3+4*L+F) (fun i _ =>
      (childCheck_steps vs i).trans (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _) (hF i)))
    rw [List.length_finRange] at h
    convert h using 1
    ring
  have hp : ps.steps≤1+d*(L+3) := by
    have hb (i : Fin d) : (rows i).length≤flat.length := by
      obtain ⟨u,v,he⟩ := List.append_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩ :
        rows i∈List.ofFn rows)
      change (rows i).length≤(List.ofFn rows).flatten.length
      rw [he,List.flatten_append,List.flatten_cons,List.length_append,List.length_append]
      omega
    have h := all_steps (fun i => positiveAndSeparated (rows i)) (List.finRange d) (L+2)
      (fun i _ => Nat.add_le_add_right ((hb i).trans hL) 2)
    rw [List.length_finRange] at h
    convert h using 1
  change 3+d+r+2*flat.length+ct.steps+ps.steps+1≤_
  unfold validationBudget
  change flat.length≤L at hL
  omega


end P13.MCFG.TemplateValidation.Metered
