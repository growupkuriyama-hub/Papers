import KuriyamaMathlib.Families.WeakFCPPositiveWeakFrames

/-! Every context of S1 accepts the singleton @. Consequently
its left and right components form a mirror pair. This gives
the lower inclusion of the desired weak closure identity. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter
open PositiveNT

theorem S1_at_mem : [atSign]∈positiveYield S1 :=
  Or.inr ⟨[],by simp [V],rfl⟩

theorem S1_frame_mirror_shape (ctx : Context Letter)
    (hc : ctx∈frames Lplus (positiveYield S1)) :
    ctx.1∈V ∧ ctx.2=(eraseHash ctx.1).reverse := by
  have hm := hc [atSign] S1_at_mem
  have hat : atSign∈ctx.1++[atSign]++ctx.2 := by simp
  have hAt : ctx.1++[atSign]++ctx.2∈L1at := by
    rcases hm with h | h
    · exact False.elim (Lprime_plain h hat)
    · exact h
  obtain ⟨v,hv,he⟩ := hAt
  have hv0 : v.count atSign=0 := List.count_eq_zero.mpr (V_plain hv)
  have hq0 : (eraseHash v).reverse.count atSign=0 :=
    List.count_eq_zero.mpr (eraseHash_reverse_plain (V_plain hv))
  have hn := congrArg (fun w : Word Letter => w.count atSign) he
  simp [List.count_append,hv0,hq0] at hn
  have hp : atSign∉ctx.1 := List.count_eq_zero.mp (by omega)
  obtain ⟨h1,h2⟩ := separator_split atSign ctx.1 ctx.2 v (eraseHash v).reverse
    hp (V_plain hv) he
  exact ⟨h1.symm ▸ hv,by rw [h1]; exact h2⟩

theorem J0_context_stable (ctx : Context Letter)
    (hp : ctx.1∈V) (hq : ctx.2∈V0) {x : Word Letter} (hx : x∈J0) :
    ctx.1++x++ctx.2∈J0 := by
  obtain ⟨v,hv,z,hz,i,rfl⟩ := hx
  exact ⟨ctx.1++v,V_append _ _ hp hv,z++ctx.2,V0_append _ _ hz hq,i,
    by simp only [List.append_assoc]⟩

theorem S1_J0_subset_closure : J0 ⊆ closure Lplus (positiveYield S1) := by
  intro x hx ctx hc
  obtain ⟨hp,hq⟩ := S1_frame_mirror_shape ctx hc
  have hq' : ctx.2∈V0 := hq.symm ▸ eraseHash_reverse_V0 hp
  exact L23_subset_Lplus (J0_subset_L23 (J0_context_stable ctx hp hq' hx))

theorem S1_union_subset_closure :
    (positiveYield S1∪J0) ⊆ closure Lplus (positiveYield S1) := by
  intro x hx
  rcases hx with h | h
  · exact subset_closure _ _ h
  · exact S1_J0_subset_closure h


theorem same_binary_mirror_cut (m s : Letter) (x : Word Letter)
    (hs : s=a ∨ s=b) (hm : m≠s) (hh : m≠hash)
    (h : [s,hash]++x++[s]∈mirrorLang m) : x∈mirrorLang m := by
  obtain ⟨v,hv,he⟩ := h
  cases v with
  | nil =>
    have hbad : s::(hash::(x++[s]))=[m] := by simpa [eraseHash,List.append_assoc] using he
    exact False.elim (hm (List.cons.inj hbad).1.symm)
  | cons u v =>
    have hfirst : s=u := (List.cons.inj (show
        s::(hash::(x++[s]))=u::(v++[m]++(eraseHash (u::v)).reverse) from
          by simpa only [List.cons_append,List.nil_append,List.append_assoc] using he)).1
    subst u
    cases v with
    | nil =>
      have hbad : s::hash::(x++[s])=s::m::(eraseHash [s]).reverse := by
        simpa only [List.cons_append,List.nil_append,List.append_assoc] using he
      exact False.elim (hh (List.cons.inj (List.cons.inj hbad).2).1.symm)
    | cons t v =>
      have hsecond : hash=t := (List.cons.inj (List.cons.inj (show
          s::hash::(x++[s])=s::t::(v++[m]++(eraseHash (s::t::v)).reverse) from
            by simpa only [List.cons_append,List.nil_append,List.append_assoc] using he)).2).1
      subst t
      have hr : mirrorRight s=[s] := by rcases hs with rfl | rfl <;> simp [mirrorRight]
      rw [mirrorRight_erase s,mirrorRight_erase hash,hr] at he
      simp only [mirrorRight,if_pos rfl,List.append_nil] at he
      have hcut : s::hash::(x++[s])=s::hash::((v++[m]++(eraseHash v).reverse)++[s]) := by
        simpa only [List.cons_append,List.nil_append,List.append_assoc] using he
      have hv' : v∈V := fun t ht => hv t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      exact ⟨v,hv',cancel_last_same s (List.cons.inj (List.cons.inj hcut).2).2⟩

theorem same_binary_completion_branches (s : Letter) (x : Word Letter)
    (hs : s=a ∨ s=b) (h : [s,hash]++x++[s]∈Lplus) :
    ([s,hash]++x++[s]∈L1∪L1at) ∨ [s,hash]++x++[s]∈L2∪L3 := by
  have hp : s≠percent := by rcases hs with rfl | rfl <;> decide
  have hf : s≠f := by rcases hs with rfl | rfl <;> decide
  change [s,hash]++x++[s]∈((((L1∪L2)∪L3)∪L4)∪L5)∪L1at at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · obtain ⟨v,hv,z,hz,k,l,he⟩ := h
    exact False.elim (protected_final_not_percent ([s,hash]++x) _ s hp hf l he)
  · obtain ⟨v,hv,z,hz,i,j,k,l,_,he⟩ := h
    exact False.elim (protected_final_not_percent ([s,hash]++x) _ s hp hf l he)
  · exact Or.inl (Or.inr h)

theorem S1_frames_iff (x : Word Letter) :
    ([a,hash]++x++[a]∈Lplus ∧ [b,hash]++x++[b]∈Lplus) ↔
      x∈positiveYield S1∪J0 := by
  constructor
  · rintro ⟨ha,hb⟩
    rcases same_binary_completion_branches a x (Or.inl rfl) ha with h | h
    · rcases h with h | h
      · exact Or.inl (Or.inl (same_binary_mirror_cut dollar a x (Or.inl rfl) (by decide) (by decide) h))
      · exact Or.inl (Or.inr (same_binary_mirror_cut atSign a x (Or.inl rfl) (by decide) (by decide) h))
    · have h2 : [a,hash]++x++[a]∈L2 := by
        rcases h with h2 | h3
        · exact h2
        · have hh := L3_initial_inequality [a] (x++[a]) (by simp [V0])
            (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
          simp at hh
      rcases same_binary_completion_branches b x (Or.inr rfl) hb with h | h
      · rcases h with h | h
        · exact Or.inl (Or.inl (same_binary_mirror_cut dollar b x (Or.inr rfl) (by decide) (by decide) h))
        · exact Or.inl (Or.inr (same_binary_mirror_cut atSign b x (Or.inr rfl) (by decide) (by decide) h))
      · have h3 : [b,hash]++x++[b]∈L3 := by
          rcases h with h2 | h3
          · have hh := L2_initial_inequality [b] (x++[b]) (by simp [V0])
              (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
            simp at hh
          · exact h3
        have hcount := L3_counts h3
        simp [List.count_append] at hcount
        have hcount' : ([a,hash]++x++[a]).count d=([a,hash]++x++[a]).count e := by
          simpa [List.count_append] using hcount
        obtain ⟨u,hu,z,hz,i,he⟩ := L2_diagonal_of_counts h2 hcount'
        obtain ⟨v,hv,y,hy,hxy⟩ := trim_diagonal_completion [a,hash] x [a] u z i
          (by simp [V]) (by simp [V0]) hu hz he
        exact Or.inr ⟨v,hv,y,hy,i,by simpa only [diagWord,List.append_assoc] using hxy⟩
  · intro h
    rcases h with h | h
    · have hhash := positive_mirror_wrap hash x (Or.inr (Or.inr rfl)) h
      have ha := positive_mirror_wrap a _ (Or.inl rfl) hhash
      have hb := positive_mirror_wrap b _ (Or.inr (Or.inl rfl)) hhash
      have inc : L1∪L1at ⊆ Lplus := by
        intro w hw
        rcases hw with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
        · exact Or.inr h
      exact ⟨by simpa [mirrorRight,List.append_assoc] using inc ha,
        by simpa [mirrorRight,List.append_assoc] using inc hb⟩
    · have ha := J0_context_stable ([a,hash],[a]) (by simp [V]) (by simp [V0]) h
      have hb := J0_context_stable ([b,hash],[b]) (by simp [V]) (by simp [V0]) h
      exact ⟨L23_subset_Lplus (J0_subset_L23 ha),L23_subset_Lplus (J0_subset_L23 hb)⟩

theorem positive_S1_exemplars :
    exemplars Lplus (↑(positiveFrames S1) : Set (Context Letter))=positiveYield S1∪J0 := by
  ext x
  constructor
  · intro h
    exact (S1_frames_iff x).mp ⟨h ([a,hash],[a]) (by simp [positiveFrames]),
      h ([b,hash],[b]) (by simp [positiveFrames])⟩
  · intro h ctx hc
    have hh := (S1_frames_iff x).mpr h
    have he : ctx=([a,hash],[a]) ∨ ctx=([b,hash],[b]) := by simpa [positiveFrames] using hc
    rcases he with rfl | rfl
    · exact hh.1
    · exact hh.2

theorem positive_S1_closure_identity :
    closure Lplus (positiveYield S1)=exemplars Lplus (↑(positiveFrames S1) : Set (Context Letter)) := by
  rw [positive_S1_exemplars]
  apply Set.Subset.antisymm _ S1_union_subset_closure
  intro x hx
  rw [← positive_S1_exemplars]
  intro ctx hc
  apply hx ctx
  intro w hw
  have h : w∈exemplars Lplus (↑(positiveFrames S1) : Set (Context Letter)) := by
    rw [positive_S1_exemplars]
    exact Or.inl hw
  exact h ctx hc

end KuriyamaMathlib.WeakFCPWitness
