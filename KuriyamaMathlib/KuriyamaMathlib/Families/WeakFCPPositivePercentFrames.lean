import KuriyamaMathlib.Families.WeakFCPPositiveS45
import KuriyamaMathlib.Families.WeakFCPFrameShape
import KuriyamaMathlib.Core.WordCuts
import KuriyamaMathlib.Distribution.Calculus

/-! Strong frame identities in the percent branch. The proof
uses the exact infinite languages and not a finite word test.
This module is independent of the remaining Q/S2/S3 grammar proofs. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter
open PositiveNT

theorem L123_no_f {w : Word Letter} (hw : w∈L123) : f∉w := by
  change w∈(L1∪L2)∪L3 at hw
  rcases hw with (h | h) | h
  · obtain ⟨v,hv,rfl⟩ := h
    have hf := V_excludes hv f (by decide) (by decide) (by decide)
    have hf' : f∉(eraseHash v).reverse := by
      intro hm
      exact hf (List.mem_filter.mp (List.mem_reverse.mp hm)).1
    simp [List.mem_append,hf,hf']
  · obtain ⟨v,hv,y,hy,z,hz,i,j,_,rfl⟩ := h
    simp [List.mem_append,powWord,
      V_excludes (V0_subset_V hv) f (by decide) (by decide) (by decide),
      V_excludes (hashTail_subset_V hy) f (by decide) (by decide) (by decide),
      V_excludes (V0_subset_V hz) f (by decide) (by decide) (by decide)]
  · obtain ⟨v,hv,y,hy,z,hz,i,j,_,rfl⟩ := h
    simp [List.mem_append,powWord,
      V_excludes (V0_subset_V hv) f (by decide) (by decide) (by decide),
      V_excludes (hashTail_subset_V hy) f (by decide) (by decide) (by decide),
      V_excludes (V0_subset_V hz) f (by decide) (by decide) (by decide)]

theorem L1at_excludes {w : Word Letter} (hw : w∈L1at) (s : Letter)
    (ha : s≠a) (hb : s≠b) (hh : s≠hash) (hm : s≠atSign) : s∉w := by
  obtain ⟨v,hv,rfl⟩ := hw
  have hs := V_excludes hv s ha hb hh
  have hs' : s∉(eraseHash v).reverse := by
    intro h
    exact hs (List.mem_filter.mp (List.mem_reverse.mp h)).1
  simp [List.mem_append,hs,hs',hm,Ne.symm hm]

theorem Lplus_f_branch {w : Word Letter} (hw : w∈Lplus) (hf : f∈w) :
    w∈L4∪L5 := by
  change w∈((L123∪L4)∪L5)∪L1at at hw
  rcases hw with ((h | h) | h) | h
  · exact False.elim (L123_no_f h hf)
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (L1at_excludes h f (by decide) (by decide) (by decide) (by decide) hf)

theorem Lplus_percent_branch {w : Word Letter} (hw : w∈Lplus) (hf : percent∈w) :
    w∈L4∪L5 := by
  change w∈((L123∪L4)∪L5)∪L1at at hw
  rcases hw with ((h | h) | h) | h
  · exact False.elim (L123_no_percent h hf)
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (L1at_excludes h percent (by decide) (by decide) (by decide) (by decide) hf)

theorem percent_drop_final_f (x p : Word Letter) (l : Nat)
    (he : x++[f]=p++[percent]++powWord f l) :
    ∃ n : Nat, x=p++[percent]++powWord f n := by
  cases l with
  | zero =>
    have h := last_letter_eq (by simpa [powWord] using he : x++[f]=p++[percent])
    cases h
  | succ l =>
    rw [powWord_snoc f l] at he
    have he' : x++[f]=(p++[percent]++powWord f l)++[f] := by
      simpa only [List.append_assoc] using he
    obtain ⟨v,hv,hx⟩ := append_suffix_compare he' (by rfl)
    have hlen := congrArg List.length hv
    simp only [List.length_append,List.length_singleton] at hlen
    have hv' : v=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨l,by simpa [hv'] using hx⟩

theorem percent_suffix_iff (x : Word Letter) :
    x++[f]∈Lplus ↔ x∈L4∪L5 := by
  constructor
  · intro h
    have h' := Lplus_f_branch h (by simp)
    rcases h' with h4 | h5
    · obtain ⟨v,hv,z,hz,k,l,he⟩ := h4
      obtain ⟨n,hn⟩ := percent_drop_final_f x
        (v++[dollar]++z++powWord c k) l he
      exact Or.inl ⟨v,hv,z,hz,k,n,hn⟩
    · obtain ⟨v,hv,z,hz,i,j,k,l,hne,he⟩ := h5
      obtain ⟨n,hn⟩ := percent_drop_final_f x
        (v++powWord c i++powWord d i++powWord e j++z++powWord c k) l he
      exact Or.inr ⟨v,hv,z,hz,i,j,k,n,hne,hn⟩
  · intro h
    rcases percent_suffix_mem h with h4 | h5
    · exact Or.inl (Or.inl (Or.inr h4))
    · exact Or.inl (Or.inr h5)

theorem positive_S45_frame_identity :
    exemplars Lplus (↑(positiveFrames S45) : Set (Context Letter))=positiveYield S45 := by
  ext x
  change (∀ C∈(↑(positiveFrames S45) : Set (Context Letter)),
    C.1++x++C.2∈Lplus) ↔ x∈L4∪L5
  constructor
  · intro h
    apply (percent_suffix_iff x).mp
    simpa only [List.nil_append] using h ([],[f]) (by simp [positiveFrames])
  · intro h C hC
    have he : C=(([],[f]) : Context Letter) := by simpa [positiveFrames] using hC
    subst C
    simpa only [List.nil_append] using (percent_suffix_iff x).mpr h

theorem positive_S45_closed :
    closure Lplus (positiveYield S45)=positiveYield S45 := by
  apply Set.Subset.antisymm _ (subset_closure _ _)
  intro x hx
  rw [← positive_S45_frame_identity]
  intro C hC
  apply hx C
  intro w hw
  have hw' : w∈exemplars Lplus (↑(positiveFrames S45) : Set (Context Letter)) := by
    rw [positive_S45_frame_identity]
    exact hw
  exact hw' C hC

end KuriyamaMathlib.WeakFCPWitness
