import KuriyamaMathlib.Families.WeakFCPPositiveBlockCuts

/-! Exact strong frame identities H,E,C,J. The first block
selects the branch, and boundary letters force the exponents. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter
open PositiveNT

theorem a_cde_mem (i j : Nat) :
    [a,hash]++(powWord c i++powWord d i++powWord e j)∈Lplus := by
  apply Or.inl
  apply Or.inl
  apply Or.inl
  apply Or.inl
  apply Or.inr
  exact ⟨[a],by simp [V0],[hash],⟨[[]],by simp [V0],rfl⟩,
    [],by simp [V0],i,j,by simp,by simp [List.append_assoc]⟩

theorem b_cde_mem (i j : Nat) :
    [b,hash]++(powWord c i++powWord d j++powWord e j)∈Lplus := by
  apply Or.inl
  apply Or.inl
  apply Or.inl
  apply Or.inr
  exact ⟨[b],by simp [V0],[hash],⟨[[]],by simp [V0],rfl⟩,
    [],by simp [V0],i,j,by simp,by simp [List.append_assoc]⟩

theorem H_frame_iff (x : Word Letter) :
    [a,hash,c]++x++[d]∈Lplus ↔ x∈positiveYield H := by
  constructor
  · intro h
    obtain ⟨i,j,he⟩ := a_hash_cde_cut x c d (Or.inl rfl) (Or.inr (Or.inl rfl))
      (by simpa [List.append_assoc] using h)
    have hj : j=0 := by
      cases j with
      | zero => rfl
      | succ j =>
        rw [powWord_snoc e j] at he
        have hh : (c::x)++[d]=(powWord c i++powWord d i++powWord e j)++[e] := by
          simpa only [List.append_assoc] using he
        cases last_letter_eq hh
    subst j
    cases i with
    | zero => simp [powWord] at he
    | succ i =>
      rw [powWord_snoc d i] at he
      have hh : c::(x++[d])=c::((powWord c i++powWord d i)++[d]) := by
        simpa only [powWord,List.replicate_succ,List.replicate_zero,List.append_nil,List.cons_append,List.append_assoc] using he
      exact ⟨i,cancel_last_same d (List.cons.inj hh).2⟩
  · rintro ⟨i,rfl⟩
    have h := a_cde_mem (i+1) 0
    rw [powWord_snoc d i] at h
    simpa [powWord,List.replicate_succ,List.append_assoc] using h

theorem E_frame_iff (x : Word Letter) :
    [a,hash,c,d]++x++[e]∈Lplus ↔ x∈positiveYield E := by
  constructor
  · intro h
    obtain ⟨i,j,he⟩ := a_hash_cde_cut (d::x) c e (Or.inl rfl) (Or.inr (Or.inr rfl))
      (by simpa [List.append_assoc] using h)
    cases i with
    | zero =>
      have hm : c∈(c::(d::x))++[e] := by simp
      rw [he] at hm
      simp [powWord,List.mem_append] at hm
    | succ i =>
      cases i with
      | succ i =>
        have hh : c::d::(x++[e])=c::c::(powWord c i++powWord d (i+2)++powWord e j) := by
          simpa only [powWord,List.replicate_succ,List.cons_append,List.append_assoc] using he
        cases (List.cons.inj (List.cons.inj hh).2).1
      | zero =>
        have hh : x++[e]=powWord e j := by
          have hc : c::d::(x++[e])=c::d::powWord e j := by
            simpa [powWord] using he
          exact (List.cons.inj (List.cons.inj hc).2).2
        cases j with
        | zero => simp [powWord] at hh
        | succ j =>
          rw [powWord_snoc e j] at hh
          exact ⟨j,cancel_last_same e hh⟩
  · rintro ⟨j,rfl⟩
    have h := a_cde_mem 1 (j+1)
    rw [powWord_snoc e j] at h
    simpa [powWord,List.append_assoc] using h

theorem J_frame_iff (x : Word Letter) :
    [b,hash,d]++x++[e]∈Lplus ↔ x∈positiveYield J := by
  constructor
  · intro h
    obtain ⟨i,j,he⟩ := b_hash_cde_cut x d e (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      (by simpa [List.append_assoc] using h)
    have hi : i=0 := by
      cases i with
      | zero => rfl
      | succ i =>
        have hh : d::(x++[e])=c::(powWord c i++powWord d j++powWord e j) := by
          simpa only [powWord,List.replicate_succ,List.cons_append,List.append_assoc] using he
        cases (List.cons.inj hh).1
    subst i
    cases j with
    | zero => simp [powWord] at he
    | succ j =>
      rw [powWord_snoc e j] at he
      have hh : d::(x++[e])=d::((powWord d j++powWord e j)++[e]) := by
        simpa only [powWord,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,List.append_assoc] using he
      exact ⟨j,cancel_last_same e (List.cons.inj hh).2⟩
  · rintro ⟨j,rfl⟩
    have h := b_cde_mem 0 (j+1)
    rw [powWord_snoc e j] at h
    simpa [powWord,List.replicate_succ,List.append_assoc] using h

theorem C_frame_iff (x : Word Letter) :
    [b,hash,c]++x++[d,e]∈Lplus ↔ x∈positiveYield C := by
  constructor
  · intro h
    obtain ⟨i,j,he⟩ := b_hash_cde_cut (x++[d]) c e (Or.inl rfl) (Or.inr (Or.inr rfl))
      (by simpa [List.append_assoc] using h)
    cases j with
    | zero =>
      have hm : e∈(c::(x++[d]))++[e] := by simp
      rw [he] at hm
      simp [powWord,List.mem_append] at hm
    | succ j =>
      cases j with
      | succ j =>
        rw [powWord_snoc e (j+1),powWord_snoc e j] at he
        have hh : ((c::x)++[d])++[e]=((powWord c i++powWord d (j+2)++powWord e j)++[e])++[e] := by
          simpa only [List.cons_append,List.append_assoc] using he
        cases last_letter_eq (cancel_last_same e hh)
      | zero =>
        have hh : ((c::x)++[d])++[e]=(powWord c i++[d])++[e] := by
          simpa [powWord,List.cons_append,List.append_assoc] using he
        have hc := cancel_last_same d (cancel_last_same e hh)
        cases i with
        | zero => simp [powWord] at hc
        | succ i =>
          have hc' : c::x=c::powWord c i := hc
          exact ⟨i,(List.cons.inj hc').2⟩
  · rintro ⟨i,rfl⟩
    have h := b_cde_mem (i+1) 1
    simpa [powWord,List.replicate_succ,List.append_assoc] using h

theorem positive_H_frame_identity :
    exemplars Lplus (↑(positiveFrames H) : Set (Context Letter))=positiveYield H := by
  ext x
  change (∀ (ctx : Context Letter) ∈(↑(positiveFrames H) : Set (Context Letter)),
    ctx.1++x++ctx.2∈Lplus) ↔ x∈positiveYield H
  constructor
  · intro h
    exact (H_frame_iff x).mp (h ([a,hash,c],[d]) (by simp [positiveFrames]))
  · intro h C hC
    have he : C=(([a,hash,c],[d]) : Context Letter) := by simpa [positiveFrames] using hC
    subst C
    exact (H_frame_iff x).mpr h

theorem positive_E_frame_identity :
    exemplars Lplus (↑(positiveFrames E) : Set (Context Letter))=positiveYield E := by
  ext x
  change (∀ (ctx : Context Letter) ∈(↑(positiveFrames E) : Set (Context Letter)),
    ctx.1++x++ctx.2∈Lplus) ↔ x∈positiveYield E
  constructor
  · intro h
    exact (E_frame_iff x).mp (h ([a,hash,c,d],[e]) (by simp [positiveFrames]))
  · intro h C hC
    have he : C=(([a,hash,c,d],[e]) : Context Letter) := by simpa [positiveFrames] using hC
    subst C
    exact (E_frame_iff x).mpr h

theorem positive_C_frame_identity :
    exemplars Lplus (↑(positiveFrames C) : Set (Context Letter))=positiveYield C := by
  ext x
  change (∀ (ctx : Context Letter) ∈(↑(positiveFrames C) : Set (Context Letter)),
    ctx.1++x++ctx.2∈Lplus) ↔ x∈positiveYield C
  constructor
  · intro h
    exact (C_frame_iff x).mp (h ([b,hash,c],[d,e]) (by simp [positiveFrames]))
  · intro h C hC
    have he : C=(([b,hash,c],[d,e]) : Context Letter) := by simpa [positiveFrames] using hC
    subst C
    exact (C_frame_iff x).mpr h

theorem positive_J_frame_identity :
    exemplars Lplus (↑(positiveFrames J) : Set (Context Letter))=positiveYield J := by
  ext x
  change (∀ (ctx : Context Letter) ∈(↑(positiveFrames J) : Set (Context Letter)),
    ctx.1++x++ctx.2∈Lplus) ↔ x∈positiveYield J
  constructor
  · intro h
    exact (J_frame_iff x).mp (h ([b,hash,d],[e]) (by simp [positiveFrames]))
  · intro h C hC
    have he : C=(([b,hash,d],[e]) : Context Letter) := by simpa [positiveFrames] using hC
    subst C
    exact (J_frame_iff x).mpr h

end KuriyamaMathlib.WeakFCPWitness
