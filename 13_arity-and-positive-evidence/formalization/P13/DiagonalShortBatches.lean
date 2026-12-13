import P13.SiteSelection

/-! Two counting details of the diagonal batch argument: full
disjoint intervals have bounded total width, and at least half
have width at most twice any upper bound on their mean. -/
namespace P13.OneHole

variable {A : Type*}

theorem disjoint_width_sum (lo hi : A→ℕ) (L R : ℕ) (xs : List A)
    (hLR : L≤R) (hOrd : xs.Pairwise (fun x y => hi x≤lo y))
    (hIn : ∀ x∈xs, L≤lo x ∧ lo x≤hi x ∧ hi x≤R) :
    (xs.map (fun x => hi x-lo x)).sum≤R-L := by
  induction xs generalizing L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hLo,hPos,hHi⟩ := hIn x List.mem_cons_self
    obtain ⟨hBefore,hTail⟩ := List.pairwise_cons.mp hOrd
    have hRest := ih (hi x) hHi hTail (fun y hy =>
      ⟨hBefore y hy,(hIn y (List.mem_cons_of_mem _ hy)).2⟩)
    simp only [List.map_cons,List.sum_cons]
    omega

theorem retain_short_half (width : A→ℕ) (xs : List A) (P : ℕ) (hP : 0<P)
    (hAvg : (xs.map width).sum≤xs.length*P) :
    ∃ ys : List A, ys.Sublist xs ∧ xs.length≤2*ys.length ∧ ∀ x∈ys, width x≤2*P := by
  let short := xs.filter (fun x => width x≤2*P)
  let long := xs.filter (fun x => 2*P<width x)
  have hCounts : short.length+long.length=xs.length := by
    clear hAvg
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : width x≤2*P
      · have h' : ¬2*P<width x := Nat.not_lt_of_ge h
        simp [short,long,List.filter_cons,h,h'] at ih ⊢
        omega
      · have h' : 2*P<width x := Nat.lt_of_not_ge h
        simp [short,long,List.filter_cons,h,h'] at ih ⊢
        omega
  have hW (x : A) (hx : x∈long) : 2*P≤width x :=
    (of_decide_eq_true (List.mem_filter.mp hx).2).le
  have hBound : (2*P)*long.length≤(long.map width).sum := by
    have hConst : (long.map (fun _ => 2*P)).sum=long.length*(2*P) := by
      rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul]
    rw [Nat.mul_comm,←hConst]
    exact List.sum_le_sum hW
  have hLe : (long.map width).sum≤(xs.map width).sum :=
    ((List.filter_sublist : long.Sublist xs).map width).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hLong : 2*long.length≤xs.length := by
    apply Nat.le_of_mul_le_mul_right _ hP
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hBound.trans (hLe.trans hAvg)
  exact ⟨short,List.filter_sublist,by omega,fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2⟩

end P13.OneHole
