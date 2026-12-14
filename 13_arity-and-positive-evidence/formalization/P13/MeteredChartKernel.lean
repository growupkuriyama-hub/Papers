import P13.FiniteRuleChart
import P13.DiagnosticSupport.WordWork

/-! A list implementation of the same chart kernel. We meter
candidate inspections and equality comparisons on marks (not the
cost of comparing the underlying words or building the raw rule list). -/
namespace P13.FiniteRuleChart.Metered
open P11.WordWork

variable {X : Type*} [DecidableEq X]

def scan (D : List X) (x : X) : Work Bool :=
  ⟨(D.map (fun y => decide (x=y))).any id,D.length+1⟩

theorem scan_exact (D : List X) (x : X) : (scan D x).value=true ↔ x∈D := by
  simp [scan,List.any_eq_true]

theorem scan_charge (D : List X) (x : X) : (scan D x).steps=D.length+1 := rfl

def checkInputs (D : List X) : List X→Work Bool
  | [] => ⟨true,1⟩
  | x::xs =>
    let h := scan D x
    let t := checkInputs D xs
    ⟨h.value && t.value,h.steps+t.steps+1⟩

theorem check_exact (D I : List X) : (checkInputs D I).value=true ↔ ∀ x∈I,x∈D := by
  induction I with
  | nil => simp [checkInputs]
  | cons x xs ih =>
    simp only [checkInputs,Bool.and_eq_true,scan_exact,ih,List.forall_mem_cons]

theorem check_charge (D I : List X) :
    (checkInputs D I).steps=1+I.length*(D.length+2) := by
  induction I with
  | nil => simp [checkInputs]
  | cons x xs ih =>
    simp only [checkInputs,scan_charge,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def insertMarked (D : List X) (x : X) : Work (List X) :=
  let h := scan D x
  ⟨if h.value then D else x::D,h.steps+1⟩

theorem insert_exact (D : List X) (x : X) :
    (insertMarked D x).value.toFinset=insert x D.toFinset := by
  dsimp only [insertMarked]
  by_cases h : (scan D x).value=true
  · rw [if_pos h,Finset.insert_eq_of_mem (List.mem_toFinset.mpr ((scan_exact D x).mp h))]
  · rw [if_neg h,List.toFinset_cons]

theorem insert_nodup (D : List X) (x : X) (hN : D.Nodup) :
    (insertMarked D x).value.Nodup := by
  dsimp only [insertMarked]
  split
  · exact hN
  · rename_i h
    exact List.nodup_cons.mpr ⟨fun hM => h ((scan_exact D x).mpr hM),hN⟩

def pass (old : List X) : List X→List (Rule X)→Work (List X)
  | D,[] => ⟨D,1⟩
  | D,r::rs =>
    let h := checkInputs old r.inputs
    let q := if h.value then insertMarked D r.head else ⟨D,1⟩
    let t := pass old q.value rs
    ⟨t.value,h.steps+q.steps+t.steps+1⟩

theorem pass_iff (old : List X) (D : List X) (rs : List (Rule X)) (x : X) :
    x∈(pass old D rs).value ↔ x∈D ∨ ∃ r∈rs, (∀ y∈r.inputs,y∈old) ∧ r.head=x := by
  induction rs generalizing D with
  | nil => simp [pass]
  | cons r rs ih =>
    let h := checkInputs old r.inputs
    change x∈(pass old (if h.value then insertMarked D r.head else ⟨D,1⟩).value rs).value ↔ _
    rw [ih]
    by_cases he : h.value=true
    · rw [if_pos he]
      have hM : x∈(insertMarked D r.head).value ↔ x=r.head ∨ x∈D := by
        rw [←List.mem_toFinset,insert_exact,Finset.mem_insert,List.mem_toFinset]
      have hG := (check_exact old r.inputs).mp he
      rw [hM]
      constructor
      · rintro ((rfl|hw)|⟨p,hp,hpD,heq⟩)
        · exact .inr ⟨r,List.mem_cons_self ..,hG,rfl⟩
        · exact .inl hw
        · exact .inr ⟨p,List.mem_cons_of_mem _ hp,hpD,heq⟩
      · rintro (hw|⟨p,hp,hpD,heq⟩)
        · exact .inl (.inr hw)
        · rcases List.mem_cons.mp hp with rfl|hp
          · exact .inl (.inl heq.symm)
          · exact .inr ⟨p,hp,hpD,heq⟩
    · rw [if_neg he]
      constructor
      · rintro (hw|⟨p,hp,hpD,heq⟩)
        · exact .inl hw
        · exact .inr ⟨p,List.mem_cons_of_mem _ hp,hpD,heq⟩
      · rintro (hw|⟨p,hp,hpD,heq⟩)
        · exact .inl hw
        · rcases List.mem_cons.mp hp with heR|hp
          · subst p
            exact (he ((check_exact old r.inputs).mpr hpD)).elim
          · exact .inr ⟨p,hp,hpD,heq⟩

theorem pass_step (D : List X) (rs : List (Rule X)) :
    (pass D D rs).value.toFinset=step rs.toFinset D.toFinset := by
  ext x
  rw [List.mem_toFinset,pass_iff]
  simp only [step,Finset.mem_union,Finset.mem_image,Finset.mem_filter,List.mem_toFinset,and_assoc]

theorem pass_nodup (old D : List X) (rs : List (Rule X)) (hD : D.Nodup) :
    (pass old D rs).value.Nodup := by
  induction rs generalizing D with
  | nil => exact hD
  | cons r rs ih =>
    dsimp only [pass]
    apply ih
    split
    · exact insert_nodup _ _ hD
    · exact hD

theorem pass_charge (U : Finset X) (old D : List X) (rs : List (Rule X)) (R : ℕ)
    (hOld : old.Nodup) (hO : old.toFinset⊆U)
    (hD : D.Nodup) (hDU : D.toFinset⊆U)
    (hU : ∀ r∈rs,r.head∈U) (hR : ∀ r∈rs,r.inputs.length≤R) :
    (pass old D rs).steps≤1+rs.length*((R+1)*(U.card+2)+3) := by
  have hOldL : old.length≤U.card := (List.toFinset_card_of_nodup hOld).symm.trans_le
    (Finset.card_le_card hO)
  induction rs generalizing D with
  | nil => simp [pass]
  | cons r rs ih =>
    have hDL : D.length≤U.card := (List.toFinset_card_of_nodup hD).symm.trans_le
      (Finset.card_le_card hDU)
    let h := checkInputs old r.inputs
    let q := if h.value then insertMarked D r.head else ⟨D,1⟩
    have hQ : q.value.Nodup := by
      dsimp only [q]
      split
      · exact insert_nodup _ _ hD
      · exact hD
    have hQU : q.value.toFinset⊆U := by
      dsimp only [q]
      split
      · rw [insert_exact]
        exact Finset.insert_subset_iff.mpr ⟨hU r (List.mem_cons_self ..),hDU⟩
      · exact hDU
    have hQT : q.steps≤U.card+2 := by
      dsimp only [q]
      split
      · change D.length+1+1≤_
        omega
      · change 1≤_
        omega
    have hHT : h.steps≤1+R*(U.card+2) := by
      unfold h
      rw [check_charge]
      exact Nat.add_le_add_left (Nat.mul_le_mul (hR r (List.mem_cons_self ..))
        (Nat.add_le_add_right hOldL 2)) _
    have hTail := ih q.value hQ hQU (fun r hr => hU r (List.mem_cons_of_mem _ hr))
      (fun r hr => hR r (List.mem_cons_of_mem _ hr))
    change h.steps+q.steps+(pass old q.value rs).steps+1≤_
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

def runList (rs : List (Rule X)) : ℕ→Work (List X)
  | 0 => ⟨[],1⟩
  | k+1 =>
    let h := runList rs k
    let t := pass h.value h.value rs
    ⟨t.value,h.steps+t.steps+1⟩

theorem runList_eq (rs : List (Rule X)) (k : ℕ) :
    (runList rs k).value.toFinset=run rs.toFinset k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runList,run,pass_step,ih]

theorem runList_nodup (rs : List (Rule X)) (k : ℕ) : (runList rs k).value.Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih => exact pass_nodup _ _ _ ih

theorem runList_charge (U : Finset X) (rs : List (Rule X)) (R : ℕ)
    (hU : ∀ r∈rs,r.head∈U) (hR : ∀ r∈rs,r.inputs.length≤R) (k : ℕ) :
    (runList rs k).steps≤1+k*(2+rs.length*((R+1)*(U.card+2)+3)) := by
  induction k with
  | zero => simp [runList]
  | succ k ih =>
    let D := (runList rs k).value
    have hn := runList_nodup rs k
    have hsub : D.toFinset⊆U := by
      rw [runList_eq]
      exact run_subset U _ (fun r hr => hU r (List.mem_toFinset.mp hr)) _
    have hp := pass_charge U D D rs R hn hsub hn hsub hU hR
    change (runList rs k).steps+(pass D D rs).steps+1≤_
    rw [Nat.add_mul,Nat.one_mul]
    omega

end P13.FiniteRuleChart.Metered
