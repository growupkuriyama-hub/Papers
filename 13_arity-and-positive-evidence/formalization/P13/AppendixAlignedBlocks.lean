import P13.AppendixWeightedAlignment

/-! An aligned word built from weights dividing B never straddles
a cut at a multiple of B. The result keeps the exact positions and
contents of all B-weight blocks. -/
namespace P13.WeightedAlignment
variable {A : Type*} (v : A→ℕ)

theorem positive_total (pos : ∀ a,0<v a) {x : List A} (hx : x≠[]) :
    0<total v x := by
  cases x with
  | nil => exact (hx rfl).elim
  | cons a x =>
    have h := pos a
    change 0<v a+total v x
    omega

theorem cut_at_boundary {b B : ℕ} {w : List A}
    (hb : b≤B) (hL : B≤b+total v w)
    (D : ∀ a∈w,v a∣B) (hA : Aligned v b w) :
    ∃ x y,w=x++y ∧ b+total v x=B := by
  induction w generalizing b with
  | nil =>
    have he : b=B := Nat.le_antisymm hb (by simpa [total] using hL)
    exact ⟨[],[],rfl,by simp [total,he]⟩
  | cons a w ih =>
    by_cases he : b=B
    · exact ⟨[],a::w,rfl,by simp [total,he]⟩
    · have hD := D a List.mem_cons_self
      obtain ⟨hDiv,hTail⟩ := hA
      have hspan : v a≤B-b := Nat.le_of_dvd (by omega) (Nat.dvd_sub hD hDiv)
      have hh : b+v a≤B := by omega
      have hH : B≤(b+v a)+total v w := by
        change B≤b+(v a+total v w) at hL
        omega
      obtain ⟨x,y,hX,hY⟩ := ih hh hH (fun c hc => D c (List.mem_cons_of_mem _ hc)) hTail
      refine ⟨a::x,y,congrArg (a::·) hX,?_⟩
      change b+(v a+total v x)=B
      omega

theorem aligned_block_shift (B : ℕ) (w : List A) (D : ∀ a∈w,v a∣B) :
    Aligned v B w ↔ Aligned v 0 w :=
  aligned_mod v (show B ≡ 0 [MOD B] by simp [Nat.ModEq]) D

theorem fixed_blocks (pos : ∀ a,0<v a) (B : ℕ) {w : List A} (D : ∀ a∈w,v a∣B) (n : ℕ) :
    Aligned v 0 w ∧ total v w=B*n ↔
      ∃ blocks : List (List A), blocks.flatten=w ∧ blocks.length=n ∧
        ∀ x∈blocks, Aligned v 0 x ∧ total v x=B := by
  constructor
  · rintro ⟨ha,hW⟩
    induction n generalizing w with
    | zero =>
      have hw : w=[] := by
        by_contra hn
        have h := positive_total v pos hn
        rw [hW,Nat.mul_zero] at h
        omega
      exact ⟨[],hw.symm,rfl,by simp⟩
    | succ n ih =>
      have hLen : B≤0+total v w := by rw [hW,Nat.mul_succ,zero_add]; omega
      obtain ⟨x,y,rfl,hB⟩ := cut_at_boundary v (Nat.zero_le _) hLen D ha
      rw [zero_add] at hB
      obtain ⟨hX,hY⟩ := (aligned_append v 0 _ _).mp ha
      rw [zero_add,hB] at hY
      have hD : ∀ a∈y,v a∣B := fun a ha => D a (List.mem_append_right _ ha)
      have hy := (aligned_block_shift v B y hD).mp hY
      rw [total_append,hB,Nat.mul_succ] at hW
      obtain ⟨bs,hbs,hn,hBys⟩ := ih hD hy (by omega)
      refine ⟨x::bs,by simp [hbs],by simp [hn],?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|he
      · exact ⟨hX,hB⟩
      · exact hBys b he
  · rintro ⟨bs,rfl,rfl,hB⟩
    induction bs with
    | nil => exact ⟨trivial,rfl⟩
    | cons b bs ih =>
      have hD : ∀ a∈bs.flatten,v a∣B := fun a ha => D a (List.mem_append_right _ ha)
      obtain ⟨ha,hEq⟩ := ih hD (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      obtain ⟨hb,hB⟩ := hB b List.mem_cons_self
      rw [List.flatten_cons,List.length_cons,total_append,hB,hEq,Nat.mul_succ]
      refine ⟨(aligned_append v 0 b bs.flatten).mpr ?_,Nat.add_comm ..⟩
      rw [zero_add,hB]
      exact ⟨hb,(aligned_block_shift v B _ hD).mpr ha⟩

end P13.WeightedAlignment
