import KuriyamaMathlib.Families.WeakFCPPositiveBlockCuts
import KuriyamaMathlib.Families.WeakFCPPositiveS23Sound
import KuriyamaMathlib.Families.WeakFCPCategoryCore
import KuriyamaMathlib.Families.WeakFCPPositiveMirror

/-! Exact exemplar sets of the two weak surplus categories.
The closure lower inclusion is a separate obligation: all
contexts accepting the category must also accept J0. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter
open PositiveNT

theorem mirror_first_binary_last (m s : Letter) (x : Word Letter) (t : Letter)
    (hs : s=a ∨ s=b) (hm : m≠s)
    (h : [s,hash]++x++[t]∈mirrorLang m) : t=s := by
  obtain ⟨v,hv,he⟩ := h
  cases v with
  | nil =>
    have hh : s::(hash::(x++[t]))=m::[] := by
      simpa [eraseHash,List.append_assoc] using he
    exact False.elim (hm (List.cons.inj hh).1.symm)
  | cons u v =>
    have hh : s::(hash::(x++[t]))=u::(v++[m]++(eraseHash (u::v)).reverse) := by
      simpa only [List.cons_append,List.nil_append,List.append_assoc] using he
    have hu : s=u := (List.cons.inj hh).1
    subst u
    have hright : mirrorRight s=[s] := by
      rcases hs with rfl | rfl <;> simp [mirrorRight]
    rw [mirrorRight_erase,hright] at he
    exact last_letter_eq (by simpa only [List.append_assoc] using he :
      ([s,hash]++x)++[t]=((s::v)++[m]++(eraseHash v).reverse)++[s])

theorem opposite_binary_completion (s t : Letter) (x : Word Letter)
    (hs : s=a ∨ s=b) (ht : t=a ∨ t=b) (hne : s≠t)
    (h : [s,hash]++x++[t]∈Lplus) :
    [s,hash]++x++[t]∈L2∪L3 := by
  have hd : dollar≠s := by rcases hs with rfl | rfl <;> decide
  have ha : atSign≠s := by rcases hs with rfl | rfl <;> decide
  have hp : t≠percent := by rcases ht with rfl | rfl <;> decide
  have hf : t≠f := by rcases ht with rfl | rfl <;> decide
  change [s,hash]++x++[t]∈((((L1∪L2)∪L3)∪L4)∪L5)∪L1at at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact False.elim (hne (mirror_first_binary_last dollar s x t hs hd h).symm)
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨v,hv,z,hz,k,l,he⟩ := h
    exact False.elim (protected_final_not_percent ([s,hash]++x) _ t hp hf l he)
  · obtain ⟨v,hv,z,hz,i,j,k,l,_,he⟩ := h
    exact False.elim (protected_final_not_percent ([s,hash]++x) _ t hp hf l he)
  · exact False.elim (hne (mirror_first_binary_last atSign s x t hs ha h).symm)

theorem a_opposite_completion (x : Word Letter)
    (h : [a,hash]++x++[b]∈Lplus) : [a,hash]++x++[b]∈L2 := by
  rcases opposite_binary_completion a b x (Or.inl rfl) (Or.inr rfl) (by decide) h with h2 | h3
  · exact h2
  · have hh := L3_initial_inequality [a] (x++[b]) (by simp [V0])
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
    simp at hh

theorem b_opposite_completion (x : Word Letter)
    (h : [b,hash]++x++[a]∈Lplus) : [b,hash]++x++[a]∈L3 := by
  rcases opposite_binary_completion b a x (Or.inr rfl) (Or.inl rfl) (by decide) h with h2 | h3
  · have hh := L2_initial_inequality [b] (x++[a]) (by simp [V0])
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
    simp at hh
  · exact h3

theorem L2_counts_cd {w : Word Letter} (h : w∈L2) : w.count c=w.count d := by
  obtain ⟨v,hv,y,hy,z,hz,i,j,_,rfl⟩ := h
  simp only [List.count_append,pow_count_same,pow_count_other c d (by decide),
    pow_count_other c e (by decide),pow_count_other d c (by decide),
    pow_count_other d e (by decide),
    V0_count_zero hv c (by decide) (by decide),V0_count_zero hv d (by decide) (by decide),
    V_count_zero (hashTail_subset_V hy) c (by decide) (by decide) (by decide),
    V_count_zero (hashTail_subset_V hy) d (by decide) (by decide) (by decide),
    V0_count_zero hz c (by decide) (by decide),V0_count_zero hz d (by decide) (by decide),
    Nat.zero_add,Nat.add_zero]

theorem L3_diagonal_of_counts_cd {w : Word Letter} (h : w∈L3)
    (hc : w.count c=w.count d) : w∈J0 := by
  obtain ⟨v,hv,y,hy,z,hz,i,j,_,he⟩ := h
  rw [he] at hc
  simp only [List.count_append,pow_count_same,pow_count_other c d (by decide),
    pow_count_other c e (by decide),pow_count_other d c (by decide),
    pow_count_other d e (by decide),
    V0_count_zero hv c (by decide) (by decide),V0_count_zero hv d (by decide) (by decide),
    V_count_zero (hashTail_subset_V hy) c (by decide) (by decide) (by decide),
    V_count_zero (hashTail_subset_V hy) d (by decide) (by decide) (by decide),
    V0_count_zero hz c (by decide) (by decide),V0_count_zero hz d (by decide) (by decide),
    Nat.zero_add,Nat.add_zero] at hc
  have hij : i=j := by omega
  subst j
  exact ⟨v++y,V_append _ _ (V0_subset_V hv) (hashTail_subset_V hy),z,hz,i,he⟩

theorem Lplus_L23_of_opposite {x : Word Letter} (hx : x∈Lplus)
    (s t : Letter) (h : s=a ∨ s=b) (ht : t=a ∨ t=b)
    (hc : [s,hash]++x++[t]∈L2∪L3) : x∈L2∪L3 := by
  have hplain : Plain ([s,hash]++x++[t]) := by
    apply Lprime_plain
    rcases hc with h2 | h3
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · exact Or.inl (Or.inl (Or.inr h3))
  have hxplain : Plain x := ((plain_append _ _).mp ((plain_append _ _).mp hplain).1).2
  have hL := (Lplus_plain_iff x hxplain).mp hx
  have h23 : [s,hash]++x++[t]∈L123 := by
    rcases hc with h2 | h3
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  have hpercent : percent∉x := by
    intro hp
    exact L123_no_percent h23 (by simp [List.mem_append,hp])
  have hdollar : dollar∉x := by
    intro hd
    rcases hc with h2 | h3
    · exact L2_no_dollar h2 (by simp [List.mem_append,hd])
    · obtain ⟨v,hv,y,hy,z,hz,i,j,_,he⟩ := h3
      have hh : dollar∈[s,hash]++x++[t] := by simp [List.mem_append,hd]
      rw [he] at hh
      simp [List.mem_append,powWord,dollar_free_V0 v hv,
        dollar_free_V y (hashTail_subset_V hy),dollar_free_V0 z hz] at hh
  change x∈(((L1∪L2)∪L3)∪L4)∪L5 at hL
  rcases hL with (((h1 | h2) | h3) | h4) | h5
  · exact False.elim (hdollar (L1_has_dollar h1))
  · exact Or.inl h2
  · exact Or.inr h3
  · obtain ⟨v,hv,z,hz,k,l,he⟩ := h4
    exact False.elim (hpercent (by rw [he]; simp))
  · obtain ⟨v,hv,z,hz,i,j,k,l,_,he⟩ := h5
    exact False.elim (hpercent (by rw [he]; simp))

theorem a_completion_of_L2 {x : Word Letter} (hx : x∈L2) :
    [a,hash]++x++[b]∈L2 := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,_,rfl⟩ := hx
  have hv := V_append _ _ (V0_subset_V hw) (hashTail_subset_V hy)
  exact ⟨[a],by simp [V0],hash::(w++y),hash_cons_mem _ hv,z++[b],
    V0_append _ _ hz (by simp [V0]),i,j,by simp,
    by simp only [List.append_assoc,List.cons_append,List.nil_append]⟩

theorem b_completion_of_L3 {x : Word Letter} (hx : x∈L3) :
    [b,hash]++x++[a]∈L3 := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,_,rfl⟩ := hx
  have hv := V_append _ _ (V0_subset_V hw) (hashTail_subset_V hy)
  exact ⟨[b],by simp [V0],hash::(w++y),hash_cons_mem _ hv,z++[a],
    V0_append _ _ hz (by simp [V0]),i,j,by simp,
    by simp only [List.append_assoc,List.cons_append,List.nil_append]⟩

theorem a_completion_of_J0 {x : Word Letter} (hx : x∈J0) :
    [a,hash]++x++[b]∈L2 := by
  obtain ⟨v,hv,z,hz,i,rfl⟩ := hx
  exact ⟨[a],by simp [V0],hash::v,hash_cons_mem _ hv,z++[b],
    V0_append _ _ hz (by simp [V0]),i,i,by simp,
    by simp only [List.append_assoc,List.cons_append,List.nil_append]⟩

theorem b_completion_of_J0 {x : Word Letter} (hx : x∈J0) :
    [b,hash]++x++[a]∈L3 := by
  obtain ⟨v,hv,z,hz,i,rfl⟩ := hx
  exact ⟨[b],by simp [V0],hash::v,hash_cons_mem _ hv,z++[a],
    V0_append _ _ hz (by simp [V0]),i,i,by simp,
    by simp only [List.append_assoc,List.cons_append,List.nil_append]⟩

theorem L23_subset_Lplus : L2∪L3 ⊆ Lplus := by
  intro x hx
  rcases hx with h2 | h3
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))

theorem S2_frames_iff (x : Word Letter) :
    (x∈Lplus ∧ [a,hash]++x++[b]∈Lplus) ↔ x∈L2∪J0 := by
  constructor
  · rintro ⟨hx,hc⟩
    have h2 := a_opposite_completion x hc
    rcases Lplus_L23_of_opposite hx a b (Or.inl rfl) (Or.inr rfl) (Or.inl h2) with h | h
    · exact Or.inl h
    · have hh := L2_counts_cd h2
      simp [List.count_append] at hh
      exact Or.inr (L3_diagonal_of_counts_cd h hh)
  · intro h
    rcases h with h | h
    · exact ⟨L23_subset_Lplus (Or.inl h),L23_subset_Lplus (Or.inl (a_completion_of_L2 h))⟩
    · exact ⟨L23_subset_Lplus (J0_subset_L23 h),L23_subset_Lplus (Or.inl (a_completion_of_J0 h))⟩

theorem S3_frames_iff (x : Word Letter) :
    (x∈Lplus ∧ [b,hash]++x++[a]∈Lplus) ↔ x∈L3∪J0 := by
  constructor
  · rintro ⟨hx,hc⟩
    have h3 := b_opposite_completion x hc
    rcases Lplus_L23_of_opposite hx b a (Or.inr rfl) (Or.inl rfl) (Or.inr h3) with h | h
    · have hh := L3_counts h3
      simp [List.count_append] at hh
      obtain ⟨v,hv,z,hz,i,he⟩ := L2_diagonal_of_counts h hh
      exact Or.inr ⟨v,hv,z,hz,i,by simpa only [diagWord,List.append_assoc] using he⟩
    · exact Or.inl h
  · intro h
    rcases h with h | h
    · exact ⟨L23_subset_Lplus (Or.inr h),L23_subset_Lplus (Or.inr (b_completion_of_L3 h))⟩
    · exact ⟨L23_subset_Lplus (J0_subset_L23 h),L23_subset_Lplus (Or.inr (b_completion_of_J0 h))⟩

theorem positive_S2_exemplars :
    exemplars Lplus (↑(positiveFrames S2) : Set (Context Letter))=L2∪J0 := by
  ext x
  constructor
  · intro h
    exact (S2_frames_iff x).mp ⟨by simpa using h ([],[]) (by simp [positiveFrames]),
      h ([a,hash],[b]) (by simp [positiveFrames])⟩
  · intro h ctx hc
    have hh := (S2_frames_iff x).mpr h
    have he : ctx=([],[]) ∨ ctx=([a,hash],[b]) := by simpa [positiveFrames] using hc
    rcases he with rfl | rfl
    · simpa using hh.1
    · exact hh.2

theorem positive_S3_exemplars :
    exemplars Lplus (↑(positiveFrames S3) : Set (Context Letter))=L3∪J0 := by
  ext x
  constructor
  · intro h
    exact (S3_frames_iff x).mp ⟨by simpa using h ([],[]) (by simp [positiveFrames]),
      h ([b,hash],[a]) (by simp [positiveFrames])⟩
  · intro h ctx hc
    have hh := (S3_frames_iff x).mpr h
    have he : ctx=([],[]) ∨ ctx=([b,hash],[a]) := by simpa [positiveFrames] using hc
    rcases he with rfl | rfl
    · simpa using hh.1
    · exact hh.2


theorem S2_closure_upper : closure Lplus L2 ⊆ L2∪J0 := by
  intro x hx
  rw [← positive_S2_exemplars]
  intro ctx hc
  apply hx ctx
  intro w hw
  have h : w∈exemplars Lplus (↑(positiveFrames S2) : Set (Context Letter)) := by
    rw [positive_S2_exemplars]
    exact Or.inl hw
  exact h ctx hc

theorem S3_closure_upper : closure Lplus L3 ⊆ L3∪J0 := by
  intro x hx
  rw [← positive_S3_exemplars]
  intro ctx hc
  apply hx ctx
  intro w hw
  have h : w∈exemplars Lplus (↑(positiveFrames S3) : Set (Context Letter)) := by
    rw [positive_S3_exemplars]
    exact Or.inl hw
  exact h ctx hc

end KuriyamaMathlib.WeakFCPWitness
