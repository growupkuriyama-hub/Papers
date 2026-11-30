import KuriyamaMathlib.Families.WeakFCPPositiveUFrame
import KuriyamaMathlib.Families.WeakFCPContextExclusion

/-! Shared exact cuts for the four elementary c/d/e categories.
An a/b first block fixes the L2/L3 branch, and a protected
first and last letter remove the surrounding V and V0 parts. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter
open PositiveNT

theorem mirror_excludes_cde (m : Letter) (x : Word Letter)
    (hx : x∈mirrorLang m) (s : Letter)
    (ha : s≠a) (hb : s≠b) (hh : s≠hash) (hm : s≠m) : s∉x := by
  obtain ⟨v,hv,rfl⟩ := hx
  have hp := V_excludes hv s ha hb hh
  have hq : s∉(eraseHash v).reverse := by
    intro h
    exact hp (List.mem_filter.mp (List.mem_reverse.mp h)).1
  simp [List.mem_append,hp,hq,hm,Ne.symm hm]

theorem protected_final_not_percent (x p : Word Letter) (s : Letter)
    (hp : s≠percent) (hf : s≠f) (l : Nat)
    (he : x++[s]=p++[percent]++powWord f l) : False := by
  cases l with
  | zero =>
    exact hp (last_letter_eq (by simpa [powWord] using he : x++[s]=p++[percent]))
  | succ l =>
    rw [powWord_snoc f l] at he
    exact hf (last_letter_eq (by simpa only [List.append_assoc] using he :
      x++[s]=(p++[percent]++powWord f l)++[f]))

theorem cde_final_L23 (x : Word Letter) (s : Letter)
    (hs : s=c ∨ s=d ∨ s=e) (hw : x++[s]∈Lplus) :
    x++[s]∈L2∪L3 := by
  have hmem : s∈x++[s] := by simp
  have ha : s≠a := by rcases hs with rfl | rfl | rfl <;> decide
  have hb : s≠b := by rcases hs with rfl | rfl | rfl <;> decide
  have hh : s≠hash := by rcases hs with rfl | rfl | rfl <;> decide
  have hd : s≠dollar := by rcases hs with rfl | rfl | rfl <;> decide
  have hat : s≠atSign := by rcases hs with rfl | rfl | rfl <;> decide
  have hp : s≠percent := by rcases hs with rfl | rfl | rfl <;> decide
  have hf : s≠f := by rcases hs with rfl | rfl | rfl <;> decide
  change x++[s]∈((((L1∪L2)∪L3)∪L4)∪L5)∪L1at at hw
  rcases hw with ((((h | h) | h) | h) | h) | h
  · exact False.elim (mirror_excludes_cde dollar _ h s ha hb hh hd hmem)
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨v,hv,z,hz,k,l,he⟩ := h
    exact False.elim (protected_final_not_percent x (v++[dollar]++z++powWord c k) s hp hf l he)
  · obtain ⟨v,hv,z,hz,i,j,k,l,_,he⟩ := h
    exact False.elim (protected_final_not_percent x (v++powWord c i++powWord d i++powWord e j++z++powWord c k) s hp hf l he)
  · exact False.elim (mirror_excludes_cde atSign _ h s ha hb hh hat hmem)

theorem hash_protected_cut (p x w y mid z : Word Letter) (s t : Letter)
    (hp : p∈V0) (hw : w∈V0) (hy : y∈HashTail) (hz : z∈V0)
    (hm : hash∉mid) (ha : s≠a) (hb : s≠b) (hh : s≠hash)
    (hta : t≠a) (htb : t≠b)
    (he : p++[hash]++(s::x++[t])=w++y++mid++z) :
    s::x++[t]=mid := by
  have hhash : hash∉mid++z := by simp [List.mem_append,hm,hash_free_V0 z hz]
  have hw' := hash_initial_block w y (mid++z) p (s::x++[t]) hw hy hp hhash
    (by simpa only [List.append_assoc] using he)
  subst w
  have hz' : z=[] := by
    by_contra hn
    have h := V0_suffix_last (p++y++mid) z (p++[hash]++(s::x)) t hz hn
      (by simpa only [List.append_assoc,List.cons_append] using he.symm)
    exact h.elim hta htb
  subst z
  obtain ⟨blocks,hblocks,hy⟩ := hy
  cases blocks with
  | nil =>
    have hy' : y=[] := by simpa using hy
    subst y
    have h : hash∈p++[hash]++(s::x++[t]) := by simp
    rw [he] at h
    simp [List.mem_append,hash_free_V0 p hp,hm] at h
  | cons v vs =>
    let tail := v++(vs.map (fun x => hash::x)).flatten
    have hy' : y=[hash]++tail := by simpa [tail] using hy
    have ht : tail∈V := V_append _ _ (V0_subset_V (hblocks v (by simp)))
      (hashTail_subset_V ⟨vs,fun a ha => hblocks a (List.mem_cons_of_mem _ ha),rfl⟩)
    have he' : p++[hash]++(s::x++[t])=p++[hash]++(tail++mid) := by
      rw [he,hy']
      simp only [List.append_assoc,List.append_nil]
    have h := (separator_split hash p (s::x++[t]) p (tail++mid)
      (hash_free_V0 p hp) (hash_free_V0 p hp) he').2
    cases ht' : tail with
    | nil => simpa [ht'] using h
    | cons a as =>
      have hfirst : s=a := (List.cons.inj (by simpa only [ht',List.cons_append] using h :
        s::(x++[t])=a::(as++mid))).1
      have hmem : a∈tail := by simp [ht']
      exact False.elim ((V_excludes ht s ha hb hh) (hfirst.symm ▸ hmem))

theorem a_hash_cde_cut (x : Word Letter) (s t : Letter)
    (hs : s=c ∨ s=d ∨ s=e) (ht : t=c ∨ t=d ∨ t=e)
    (h : [a,hash]++(s::x++[t])∈Lplus) :
    ∃ i j : Nat, s::x++[t]=powWord c i++powWord d i++powWord e j := by
  have h23 := cde_final_L23 ([a,hash]++(s::x)) t ht
    (by simpa only [List.append_assoc] using h)
  have h23' : [a]++[hash]++(s::x++[t])∈L2∪L3 := by
    simpa only [List.append_assoc] using h23
  rcases h23' with h2 | h3
  · obtain ⟨w,hw,y,hy,z,hz,i,j,_,he⟩ := h2
    refine ⟨i,j,hash_protected_cut [a] x w y _ z s t (by simp [V0]) hw hy hz ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [powWord,List.mem_append]
    · rcases hs with rfl | rfl | rfl <;> decide
    · rcases hs with rfl | rfl | rfl <;> decide
    · rcases hs with rfl | rfl | rfl <;> decide
    · rcases ht with rfl | rfl | rfl <;> decide
    · rcases ht with rfl | rfl | rfl <;> decide
    · simpa only [List.append_assoc] using he
  · have hh := L3_initial_inequality [a] (s::x++[t]) (by simp [V0]) h3
    simp at hh

theorem b_hash_cde_cut (x : Word Letter) (s t : Letter)
    (hs : s=c ∨ s=d ∨ s=e) (ht : t=c ∨ t=d ∨ t=e)
    (h : [b,hash]++(s::x++[t])∈Lplus) :
    ∃ i j : Nat, s::x++[t]=powWord c i++powWord d j++powWord e j := by
  have h23 := cde_final_L23 ([b,hash]++(s::x)) t ht
    (by simpa only [List.append_assoc] using h)
  have h23' : [b]++[hash]++(s::x++[t])∈L2∪L3 := by
    simpa only [List.append_assoc] using h23
  rcases h23' with h2 | h3
  · have hh := L2_initial_inequality [b] (s::x++[t]) (by simp [V0]) h2
    simp at hh
  · obtain ⟨w,hw,y,hy,z,hz,i,j,_,he⟩ := h3
    refine ⟨i,j,hash_protected_cut [b] x w y _ z s t (by simp [V0]) hw hy hz ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [powWord,List.mem_append]
    · rcases hs with rfl | rfl | rfl <;> decide
    · rcases hs with rfl | rfl | rfl <;> decide
    · rcases hs with rfl | rfl | rfl <;> decide
    · rcases ht with rfl | rfl | rfl <;> decide
    · rcases ht with rfl | rfl | rfl <;> decide
    · simpa only [List.append_assoc] using he

end KuriyamaMathlib.WeakFCPWitness
