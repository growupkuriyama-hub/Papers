import P13.AppendixRadixShortMarks

/-! All original rules have an actual marked witness of length
at most the number of radix levels times the radix. -/
namespace P13.AppendixRadix
open P11.FixedTyping P13.OriginalThickness

theorem every_rule_short (D n : ℕ) (r : (grammar D n).RuleName) :
    ∃ w,Uses (grammar D n) r [.inr (.inl (last (D+1)))] w ∧ w.length ≤ (D+1)*radix n := by
  obtain ⟨t,he⟩ := rule_cases r.property
  have hr : (⟨rule t,legal t⟩ : (grammar D n).RuleName)=r := Subtype.ext he
  rw [←hr]
  let R : (grammar D n).RuleName := ⟨rule t,legal t⟩
  change ∃ w,Uses (grammar D n) R [.inr (.inl (last (D+1)))] w ∧ w.length ≤ (D+1)*radix n
  have hK : 1 < radix n := positive_radix n
  have finish {i : ℕ} (hi : i ≤ D+1) {u : List (Letter D)}
      (hU : Uses (grammar D n) R [.inr (.inl ⟨i,Nat.lt_succ_of_le hi⟩)] u)
      (hB : u.length ≤ i+1 ∨ 0 < i ∧ u.length ≤ radix n) :
      ∃ w,Uses (grammar D n) R [.inr (.inl (last (D+1)))] w ∧ w.length ≤ (D+1)*radix n := by
    obtain ⟨w,hW,hE⟩ := extend_base R hi le_rfl hU
    refine ⟨w,hW,?_⟩
    rw [hE]
    rcases hB with hc|⟨hp,hc⟩
    · calc
        _  ≤  i+1+(D+1-i)*(radix n-1) := Nat.add_le_add_right hc _
        _  ≤  i+(D+1-i)*(radix n-1)+1 := by omega
        _  ≤  (D+1)*(radix n-1)+1 := by
          have hm : (D+1)*(radix n-1)=i*(radix n-1)+(D+1-i)*(radix n-1) :=
            (congrArg (fun k => k*(radix n-1)) (show D+1=i+(D+1-i) by omega)).trans (Nat.add_mul ..)
          rw [hm]
          exact Nat.add_le_add_right (Nat.add_le_add_right
            (by simpa only [Nat.mul_one] using
              (Nat.mul_le_mul_left i (show 1 ≤ radix n-1 by omega))) _) 1
        _  ≤  _ := by
          have hh : (D+1)*(radix n-1)+(D+1)=(D+1)*radix n := by
            calc
              _ = (D+1)*((radix n-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
              _ = _ := congrArg (fun k => (D+1)*k) (by omega)
          exact (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _).trans_eq hh
    · have hb : D+1-i ≤ D := by omega
      calc
        _  ≤  radix n+D*radix n :=
          Nat.add_le_add hc (Nat.mul_le_mul hb (Nat.sub_le ..))
        _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rcases t with (i|(i|(⟨i,j⟩|i)))
  · have hi : i.val ≤ D+1 := Nat.le_of_lt i.isLt
    exact finish hi (uses_at_root R (.letter .nil)) (.inl (by simp))
  · have hi : i.val+1 ≤ D+1 := i.isLt
    have hb := uses_at_root R (base_shortcut i)
    obtain ⟨w,hw,hl⟩ := stage_to_base R i 0 hb
    have hl' : w.length=radix n := by change w.length+1=1+radix n at hl; omega
    exact finish hi hw (.inr ⟨Nat.succ_pos _,hl'.le⟩)
  · have hi : i.val+1 ≤ D+1 := i.isLt
    have hj : j.val ≤ n := Nat.le_of_lt_succ (j.isLt.trans (Nat.lt_succ_self n))
    have p := short_stage i j.val hj
    have hm := uses_at_root R (p.append p)
    obtain ⟨w,hw,hl⟩ := stage_to_base R i ⟨j.val+1,Nat.lt_succ_of_le j.isLt⟩ hm
    simp only [List.length_append,List.length_replicate] at hl
    change w.length+2^(j.val+1)=(2^j.val+2^j.val)+radix n at hl
    rw [pow_succ,Nat.mul_two] at hl
    have hl' : w.length=radix n := by omega
    exact finish hi hw (.inr ⟨Nat.succ_pos _,hl'.le⟩)
  · have hi : i.val+1 ≤ D+1 := i.isLt
    have p := short_stage i n le_rfl
    have hM := uses_at_root R (p.append p)
    have hl : (List.replicate (2^n) i++List.replicate (2^n) i).length=radix n := by
      simp [List.length_append,radix,pow_succ,Nat.mul_two]
    exact finish hi hM (.inr ⟨Nat.succ_pos _,hl.le⟩)

theorem radix_thickness (D n : ℕ) : RuleThickness (grammar D n) ((D+1)*radix n) := by
  refine ⟨Nat.mul_pos (Nat.succ_pos _) ((by decide : 0 < 1).trans (positive_radix n)),fun r => ?_⟩
  obtain ⟨w,hW,hL⟩ := every_rule_short D n r
  exact ⟨_,Finset.mem_singleton_self _,w,hW,hL⟩

end P13.AppendixRadix
