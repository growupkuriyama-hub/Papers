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

end KuriyamaMathlib.WeakFCPWitness
