import KuriyamaMathlib.Families.WeakFCPPositiveNullableCuts
import KuriyamaMathlib.Families.WeakFCPPositiveMirrorFrames
import KuriyamaMathlib.Distribution.NonemptyRefinement

/-! The appendix's Claim for L2 and L3, including deletion of
epsilon and the lower inclusions of the weak closure identities. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter
open PositiveNT

def nullableProbe (n t : Nat) : Word Letter :=
  [hash,c]++powWord d n++powWord e t++[a]

theorem nullableProbe_ne (n t : Nat) : nullableProbe n t≠[] := by
  simp [nullableProbe]

theorem nullableProbe_L2 (t : Nat) : nullableProbe 1 t∈L2 := by
  exact ⟨[],by simp [V0],[hash],⟨[[]],by simp [V0],rfl⟩,[a],by simp [V0],
    1,t,by simp,by simp [nullableProbe,powWord,List.append_assoc]⟩

theorem nullableProbe_L3 : nullableProbe 2 2∈L3 := by
  exact ⟨[],by simp [V0],[hash],⟨[[]],by simp [V0],rfl⟩,[a],by simp [V0],
    1,2,by simp,by simp [nullableProbe,powWord,List.append_assoc]⟩

theorem probe_completion_branches (p q : Word Letter) (n t : Nat) (hn : 0<n)
    (h : p++nullableProbe n t++q∈Lplus) :
    p++nullableProbe n t++q∈(L2∪L3)∪L5 := by
  have hd : d∈p++nullableProbe n t++q := by
    cases n with
    | zero => omega
    | succ n => simp [nullableProbe,powWord,List.mem_append]
  change p++nullableProbe n t++q∈((((L1∪L2)∪L3)∪L4)∪L5)∪L1at at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact False.elim (mirror_excludes_cde dollar _ h d (by decide) (by decide) (by decide) (by decide) hd)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · obtain ⟨v,hv,z,hz,k,l,he⟩ := h
    rw [he] at hd
    simp [List.mem_append,powWord,V_excludes hv d (by decide) (by decide) (by decide),
      V_excludes (V0_subset_V hz) d (by decide) (by decide) (by decide)] at hd
  · exact Or.inr h
  · exact False.elim (mirror_excludes_cde atSign _ h d (by decide) (by decide) (by decide) (by decide) hd)

theorem S2_nonempty_frame_shape (ctx : Context Letter)
    (hc : ctx∈frames Lplus (nonemptyPart L2)) : ctx.1∈V ∧ ctx.2∈V0 := by
  let t := ctx.2.count c
  have h := hc (nullableProbe 1 t) ⟨nullableProbe_L2 t,nullableProbe_ne 1 t⟩
  rcases probe_completion_branches _ _ 1 t (by decide) h with h23 | h5
  · exact L23_probe_cut _ _ 1 t (by decide) h23
  · obtain ⟨_,hp,z,hz,k,l,hne,he⟩ := L5_probe_cut _ _ 1 t (by decide) h5
    have hk : ctx.2.count c=k := by
      rw [he]
      simp [percentTail,List.count_append,powWord,V0_count_zero hz c (by decide) (by decide)]
      exact pow_count_other c f (by decide) l
    exact False.elim (hne hk)

theorem S3_nonempty_frame_shape (ctx : Context Letter)
    (hc : ctx∈frames Lplus (nonemptyPart L3)) : ctx.1∈V ∧ ctx.2∈V0 := by
  have h := hc (nullableProbe 2 2) ⟨nullableProbe_L3,nullableProbe_ne 2 2⟩
  rcases probe_completion_branches _ _ 2 2 (by decide) h with h23 | h5
  · exact L23_probe_cut _ _ 2 2 (by decide) h23
  · have hh := (L5_probe_cut _ _ 2 2 (by decide) h5).1
    omega

theorem S2_frames_nonempty :
    frames Lplus (nonemptyPart L2)=frames Lplus L2 := by
  apply frames_nonemptyPart_of_epsilon
  intro ctx hc
  obtain ⟨hp,hq⟩ := S2_nonempty_frame_shape ctx hc
  exact L23_subset_Lplus (V_subset_L23 (V_append _ _ hp (V0_subset_V hq)))

theorem S3_frames_nonempty :
    frames Lplus (nonemptyPart L3)=frames Lplus L3 := by
  apply frames_nonemptyPart_of_epsilon
  intro ctx hc
  obtain ⟨hp,hq⟩ := S3_nonempty_frame_shape ctx hc
  exact L23_subset_Lplus (V_subset_L23 (V_append _ _ hp (V0_subset_V hq)))

theorem S2_closure_lower : L2∪J0 ⊆ closure Lplus L2 := by
  intro x hx
  rcases hx with h | h
  · exact subset_closure _ _ h
  · intro ctx hc
    have hc' : ctx∈frames Lplus (nonemptyPart L2) := by rwa [S2_frames_nonempty]
    obtain ⟨hp,hq⟩ := S2_nonempty_frame_shape ctx hc'
    exact L23_subset_Lplus (J0_subset_L23 (J0_context_stable ctx hp hq h))

theorem S3_closure_lower : L3∪J0 ⊆ closure Lplus L3 := by
  intro x hx
  rcases hx with h | h
  · exact subset_closure _ _ h
  · intro ctx hc
    have hc' : ctx∈frames Lplus (nonemptyPart L3) := by rwa [S3_frames_nonempty]
    obtain ⟨hp,hq⟩ := S3_nonempty_frame_shape ctx hc'
    exact L23_subset_Lplus (J0_subset_L23 (J0_context_stable ctx hp hq h))

theorem positive_S2_closure_identity :
    closure Lplus (positiveYield S2)=exemplars Lplus (↑(positiveFrames S2) : Set (Context Letter)) := by
  rw [positive_S2_exemplars]
  exact Set.Subset.antisymm S2_closure_upper S2_closure_lower

theorem positive_S3_closure_identity :
    closure Lplus (positiveYield S3)=exemplars Lplus (↑(positiveFrames S3) : Set (Context Letter)) := by
  rw [positive_S3_exemplars]
  exact Set.Subset.antisymm S3_closure_upper S3_closure_lower

end KuriyamaMathlib.WeakFCPWitness
