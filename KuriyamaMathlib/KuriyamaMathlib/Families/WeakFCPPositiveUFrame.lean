import KuriyamaMathlib.Families.WeakFCPPositivePercentFrames

/-! Exact U frame: the two added letters shift both unequal
exponents by one. Prefix and suffix cuts enforce the L5 branch. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter
open PositiveNT

theorem cancel_last_same {x y : Word Letter} (s : Letter)
    (h : x++[s]=y++[s]) : x=y := by
  have hr : s::x.reverse=s::y.reverse := by
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using congrArg List.reverse h
  simpa only [List.reverse_reverse] using congrArg List.reverse (List.cons.inj hr).2

theorem U_frame_iff (x : Word Letter) :
    [e]++x++[c,percent]∈Lplus ↔ x∈positiveYield U := by
  constructor
  · intro hw
    have hp := Lplus_percent_branch hw (by simp)
    rcases hp with h4 | h5
    · obtain ⟨v,hv,z,hz,k,l,he⟩ := h4
      cases v with
      | nil =>
        have hh : e::(x++[c,percent])=dollar::(z++powWord c k++[percent]++powWord f l) := by
          simpa only [List.nil_append,List.singleton_append,List.cons_append,List.append_assoc,List.nil_append] using he
        cases (List.cons.inj hh).1
      | cons s v =>
        have hh : e::(x++[c,percent])=s::(v++[dollar]++z++powWord c k++[percent]++powWord f l) := by
          simpa only [List.singleton_append,List.cons_append,List.append_assoc,List.nil_append] using he
        have hs := hv s (by simp)
        have h := (List.cons.inj hh).1
        subst s
        rcases hs with h | h | h <;> cases h
    · obtain ⟨v,hv,z,hz,i,j,k,l,hne,he⟩ := h5
      have hvnil : v=[] := by
        cases v with
        | nil => rfl
        | cons s v =>
          have hh : e::(x++[c,percent])=s::(v++powWord c i++powWord d i++powWord e j++z++powWord c k++[percent]++powWord f l) := by
            simpa only [List.singleton_append,List.cons_append,List.append_assoc,List.nil_append] using he
          have hs := hv s (by simp)
          have h := (List.cons.inj hh).1
          subst s
          rcases hs with h | h | h <;> cases h
      subst v
      have hi : i=0 := by
        cases i with
        | zero => rfl
        | succ i =>
          have hh : e::(x++[c,percent])=c::(powWord c i++powWord d (i+1)++powWord e j++z++powWord c k++[percent]++powWord f l) := by
            simpa only [List.nil_append,List.singleton_append,List.cons_append,List.append_assoc,powWord,List.replicate_succ] using he
          cases (List.cons.inj hh).1
      subst i
      have hl : l=0 := by
        cases l with
        | zero => rfl
        | succ l =>
          rw [powWord_snoc f l] at he
          have hh : ([e]++x++[c])++[percent]=
              ([]++powWord c 0++powWord d 0++powWord e j++z++powWord c k++[percent]++powWord f l)++[f] := by
            simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
          cases last_letter_eq hh
      subst l
      have hcut : ([e]++x++[c])++[percent]=(powWord e j++z++powWord c k)++[percent] := by
        simpa [powWord,List.append_assoc] using he
      have hmid := cancel_last_same percent hcut
      cases j with
      | zero =>
        have hm : e∈[e]++x++[c] := by simp
        rw [hmid] at hm
        have hz' := V_excludes (V0_subset_V hz) e (by decide) (by decide) (by decide)
        simp [powWord,List.mem_append,hz'] at hm
      | succ j =>
        have he' : e::(x++[c])=e::(powWord e j++z++powWord c k) := by
          simpa only [powWord,List.replicate_succ,List.singleton_append,List.cons_append,List.append_assoc,List.nil_append] using hmid
        have hmid' : x++[c]=powWord e j++z++powWord c k := (List.cons.inj he').2
        cases k with
        | zero =>
          have hm : c∈x++[c] := by simp
          rw [hmid'] at hm
          have hz' := V_excludes (V0_subset_V hz) c (by decide) (by decide) (by decide)
          simp [powWord,List.mem_append,hz'] at hm
        | succ k =>
          rw [powWord_snoc c k] at hmid'
          have hmid'' : x++[c]=(powWord e j++z++powWord c k)++[c] := by
            simpa only [List.append_assoc] using hmid'
          exact ⟨z,hz,j,k,by omega,cancel_last_same c hmid''⟩
  · rintro ⟨z,hz,j,k,hne,rfl⟩
    apply Or.inl
    apply Or.inr
    refine ⟨[],by simp [V],z,hz,0,j+1,k+1,0,by omega,?_⟩
    rw [powWord_snoc c k]
    simp [powWord,List.replicate_succ,List.append_assoc]

theorem positive_U_frame_identity :
    exemplars Lplus (↑(positiveFrames U) : Set (Context Letter))=positiveYield U := by
  ext x
  change (∀ C∈(↑(positiveFrames U) : Set (Context Letter)),
    C.1++x++C.2∈Lplus) ↔ x∈positiveYield U
  constructor
  · intro h
    exact (U_frame_iff x).mp (h ([e],[c,percent]) (by simp [positiveFrames]))
  · intro h C hC
    have he : C=(([e],[c,percent]) : Context Letter) := by simpa [positiveFrames] using hC
    subst C
    exact (U_frame_iff x).mpr h

end KuriyamaMathlib.WeakFCPWitness
