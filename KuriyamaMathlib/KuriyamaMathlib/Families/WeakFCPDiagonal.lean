import KuriyamaMathlib.Families.WeakFCPWitness

/-! Language-specific arithmetic for KY2017 Lemma 13.
The nested-pumping argument must separately establish the shape of
the category and of its frames, and the bound on diagonal yields. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter

def diagWord (n : Nat) : Word Letter := powWord c n++powWord d n++powWord e n
def percentTail (k l : Nat) : Word Letter := powWord c k++[percent]++powWord f l

def OldFrameShape (C : Context Letter) : Prop :=
  C.1 ∈ V ∧ (C.2 ∈ V0 ∨ ∃ z ∈ V0, ∃ k l : Nat, C.2=z++percentTail k l)

theorem diag_old_context (u v : Word Letter) (hu : u∈V) (hv : v∈V0)
    (n : Nat) : u++diagWord n++v ∈ Lprime := by
  have hj : u++diagWord n++v ∈ J0 :=
    ⟨u,hu,v,hv,n,by simp only [diagWord,List.append_assoc]⟩
  rcases J0_subset_L23 hj with h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))

theorem diag_percent_context (u z : Word Letter) (hu : u∈V) (hz : z∈V0)
    (n k l : Nat) (hne : n≠k) :
    u++diagWord n++(z++percentTail k l) ∈ Lprime := by
  apply Or.inr
  exact ⟨u,hu,z,hz,n,n,k,l,hne,
    by simp only [diagWord,percentTail,List.append_assoc]⟩

theorem old_frame_shape_eventually (C : Context Letter) (h : OldFrameShape C) :
    ∃ b : Nat, ∀ n≥b, C.1++diagWord n++C.2 ∈ Lprime := by
  rcases h with ⟨hu,hv | ⟨z,hz,k,l,he⟩⟩
  · exact ⟨0,fun n _ => diag_old_context _ _ hu hv n⟩
  · refine ⟨k+1,fun n hn => ?_⟩
    rw [he]
    exact diag_percent_context _ _ hu hz n k l (by omega)

theorem V_excludes {w : Word Letter} (hw : w∈V) (x : Letter)
    (ha : x≠a) (hb : x≠b) (hh : x≠hash) : x∉w := by
  intro hx
  rcases hw x hx with he | he | he
  · exact ha he
  · exact hb he
  · exact hh he

theorem V_count_zero {w : Word Letter} (hw : w∈V) (x : Letter)
    (ha : x≠a) (hb : x≠b) (hh : x≠hash) : w.count x=0 := by
  exact List.count_eq_zero.mpr (V_excludes hw x ha hb hh)

theorem V0_count_zero {w : Word Letter} (hw : w∈V0) (x : Letter)
    (ha : x≠a) (hb : x≠b) : w.count x=0 := by
  apply List.count_eq_zero.mpr
  intro hx
  rcases hw x hx with he | he
  · exact ha he
  · exact hb he

theorem pow_count_same (x : Letter) (n : Nat) : (powWord x n).count x=n := by
  simp [powWord]

theorem pow_count_other (x y : Letter) (h : x≠y) (n : Nat) :
    (powWord y n).count x=0 := by
  apply List.count_eq_zero.mpr
  intro hm
  exact h (List.eq_of_mem_replicate hm)

theorem diag_percent_not_L5 (n : Nat) :
    diagWord n++percentTail n 0 ∉ L5 := by
  rintro ⟨v,hv,z,hz,i,j,k,l,hne,he⟩
  have hd := congrArg (fun w : Word Letter => w.count d) he
  have hc := congrArg (fun w : Word Letter => w.count c) he
  have hE := congrArg (fun w : Word Letter => w.count e) he
  simp only [diagWord,percentTail,powWord,List.count_append,List.count_replicate] at hd hc hE
  simp [V_count_zero hv d (by decide) (by decide) (by decide),
    V0_count_zero hz d (by decide) (by decide)] at hd
  simp [V_count_zero hv c (by decide) (by decide) (by decide),
    V0_count_zero hz c (by decide) (by decide)] at hc
  simp [V_count_zero hv e (by decide) (by decide) (by decide),
    V0_count_zero hz e (by decide) (by decide)] at hE
  exact hne (by omega)

def CategoryShape (K : Set (Word Letter)) : Prop :=
  ∀ w∈K, (∃ u∈V, ∃ z∈V0, w=u++[dollar]++z) ∨
    (∃ u∈V, ∃ z∈V0, ∃ i : Nat, w=u++diagWord i++z)

theorem bounded_category_percent_frame (K : Set (Word Letter))
    (hshape : CategoryShape K) (B : Nat)
    (hb : ∀ u∈V, ∀ z∈V0, ∀ i, u++diagWord i++z∈K → i≤B)
    (n : Nat) (hn : B<n) :
    (([],percentTail n 0) : Context Letter) ∈ frames Lprime K := by
  intro w hw
  rcases hshape w hw with ⟨u,hu,z,hz,rfl⟩ | ⟨u,hu,z,hz,i,rfl⟩
  · apply Or.inl
    apply Or.inr
    exact ⟨u,hu,z,hz,n,0,by simp only [percentTail,List.nil_append,List.append_assoc]⟩
  · have hi := hb u hu z hz i hw
    have hh := diag_percent_context u z hu hz i n 0 (by omega)
    simpa only [List.nil_append,List.append_assoc] using hh

theorem L123_no_percent {w : Word Letter} (hw : w∈L123) : percent∉w := by
  change w ∈ (L1 ∪ L2) ∪ L3 at hw
  rcases hw with (h | h) | h
  · obtain ⟨v,hv,rfl⟩ := h
    have hp := V_excludes hv percent (by decide) (by decide) (by decide)
    have he : percent∉(eraseHash v).reverse := by
      intro hm
      exact hp (List.mem_filter.mp (List.mem_reverse.mp hm)).1
    simp [List.mem_append,hp,he]
  · obtain ⟨u,hu,y,hy,z,hz,i,j,_,rfl⟩ := h
    have h1 := V_excludes (V0_subset_V hu) percent (by decide) (by decide) (by decide)
    have h2 := V_excludes (hashTail_subset_V hy) percent (by decide) (by decide) (by decide)
    have h3 := V_excludes (V0_subset_V hz) percent (by decide) (by decide) (by decide)
    simp [List.mem_append,powWord,h1,h2,h3]
  · obtain ⟨u,hu,y,hy,z,hz,i,j,_,rfl⟩ := h
    have h1 := V_excludes (V0_subset_V hu) percent (by decide) (by decide) (by decide)
    have h2 := V_excludes (hashTail_subset_V hy) percent (by decide) (by decide) (by decide)
    have h3 := V_excludes (V0_subset_V hz) percent (by decide) (by decide) (by decide)
    simp [List.mem_append,powWord,h1,h2,h3]

theorem diag_percent_not_Lprime (n : Nat) :
    diagWord n++percentTail n 0 ∉ Lprime := by
  intro hw
  change diagWord n++percentTail n 0 ∈ (L123 ∪ L4) ∪ L5 at hw
  rcases hw with (h | h) | h
  · exact L123_no_percent h (by simp [diagWord,percentTail])
  · obtain ⟨v,hv,z,hz,k,l,he⟩ := h
    have hd : dollar∈diagWord n++percentTail n 0 := by rw [he]; simp
    simp [diagWord,percentTail,powWord,List.mem_append] at hd
  · exact diag_percent_not_L5 n h

theorem bounded_category_diagonal_excluded (K : Set (Word Letter))
    (hshape : CategoryShape K) (B : Nat)
    (hb : ∀ u∈V, ∀ z∈V0, ∀ i, u++diagWord i++z∈K → i≤B) :
    ∀ n>B, diagWord n∉closure Lprime K := by
  intro n hn h
  have hc := bounded_category_percent_frame K hshape B hb n hn
  apply diag_percent_not_Lprime n
  simpa only [List.nil_append] using h ([],percentTail n 0) hc

theorem category_eventual_diagonal_obstruction (K : Set (Word Letter))
    (hshape : CategoryShape K)
    (hframes : ∀ C∈frames Lprime K, OldFrameShape C)
    (B : Nat)
    (hb : ∀ u∈V, ∀ z∈V0, ∀ i, u++diagWord i++z∈K → i≤B) :
    (∀ C∈frames Lprime K, ∃ b : Nat, ∀ n≥b, C.1++diagWord n++C.2∈Lprime) ∧
    (∃ b : Nat, ∀ n≥b, diagWord n∉closure Lprime K) := by
  exact ⟨fun C h => old_frame_shape_eventually C (hframes C h),
    ⟨B+1,fun n hn => bounded_category_diagonal_excluded K hshape B hb n (by omega)⟩⟩

end KuriyamaMathlib.WeakFCPWitness
