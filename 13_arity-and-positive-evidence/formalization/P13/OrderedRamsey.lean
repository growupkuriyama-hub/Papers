import P13.SiteSelection

/-! A quantitative finite Ramsey bound for ordered cuts.
One arm of a star is selected at each recursion; a second
pigeonhole step makes the star colours agree. Only a constant
in the number of colours is needed for the width theorem. -/
namespace P13.OneHole

variable {V C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]

def starBudget (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => c*starBudget c k+1

theorem ordered_stars (color : V → V → C) (xs : List V) (k : ℕ)
    (h : starBudget (Fintype.card C) k≤xs.length) :
    ∃ rows : List (V×C), rows.length=k ∧ (rows.map Prod.fst).Sublist xs ∧
      rows.Pairwise (fun x y => color x.1 y.1=x.2) := by
  induction k generalizing xs with
  | zero => exact ⟨[],rfl,List.nil_sublist _,List.Pairwise.nil⟩
  | succ k ih =>
    cases xs with
    | nil => simp [starBudget] at h
    | cons x xs =>
      have hc : 0<Fintype.card C := Fintype.card_pos
      obtain ⟨c,hc'⟩ := largest_key_group (color x) xs
      have hb : Fintype.card C*starBudget (Fintype.card C) k≤xs.length :=
        Nat.le_of_succ_le_succ h
      have hMul := hb.trans hc'
      rw [Nat.mul_comm (Fintype.card C),Nat.mul_comm (Fintype.card C)] at hMul
      have hNext := Nat.le_of_mul_le_mul_right hMul hc
      obtain ⟨r,hr,hSub,hPairs⟩ := ih (xs.filter (fun z => color x z=c)) hNext
      refine ⟨(x,c)::r,by simp [hr],?_,List.pairwise_cons.mpr ⟨?_,hPairs⟩⟩
      · exact (hSub.trans List.filter_sublist).cons₂ _
      · intro y hy
        have hh := hSub.subset (List.mem_map.mpr ⟨y,hy,rfl⟩)
        exact of_decide_eq_true (List.mem_filter.mp hh).2

def homogeneousBudget (c k : ℕ) : ℕ := starBudget c (c*k+1)

theorem ordered_homogeneous (color : V → V → C) (xs : List V) (k : ℕ)
    (h : homogeneousBudget (Fintype.card C) k≤xs.length) :
    ∃ c : C, ∃ ys : List V, ys.length=k ∧ ys.Sublist xs ∧
      ys.Pairwise (fun x y => color x y=c) := by
  classical
  obtain ⟨rows,hRows,hSub,hPairs⟩ := ordered_stars color xs _ h
  obtain ⟨c,hc⟩ := largest_key_group Prod.snd rows
  let rs := rows.filter (fun x => x.2=c)
  have hBig : k≤rs.length := by
    by_contra h
    have hm : Fintype.card C*rs.length≤Fintype.card C*k :=
      Nat.mul_le_mul_left _ (by omega)
    change rows.length≤Fintype.card C*rs.length at hc
    omega
  let rs' := rs.take k
  have hLen : rs'.length=k := by simp only [rs',List.length_take,Nat.min_eq_left hBig]
  have hrs : rs'.Sublist rows := (List.take_sublist _ _).trans List.filter_sublist
  have hTag (p : V×C) (hp : p∈rs') : p.2=c := by
    have hr : p∈rs := (List.take_sublist _ _).subset hp
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  have hC : rs'.Pairwise (fun x y => color x.1 y.1=c) :=
    (hPairs.sublist hrs).imp_of_mem (fun {x _} hx _ he => he.trans (hTag x hx))
  exact ⟨c,rs'.map Prod.fst,by simpa only [List.length_map] using hLen,
    (hrs.map _).trans hSub,List.pairwise_map.mpr hC⟩

end P13.OneHole
