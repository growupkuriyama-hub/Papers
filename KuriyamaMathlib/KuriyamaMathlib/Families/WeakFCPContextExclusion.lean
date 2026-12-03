import KuriyamaMathlib.Families.WeakFCPImbalanceInterface

/-! The first hash fixes the initial block of L2/L3; a nonempty
a/b suffix excludes L4/L5. These are language-specific membership
facts, independent of pumping and of the grammar presentation. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter

theorem hash_free_V0 (w : Word Letter) (hw : w∈V0) : hash∉w := by
  intro h
  rcases hw hash h with h | h <;> cases h

theorem hash_initial_block (w y z p q : Word Letter)
    (hw : w∈V0) (hy : y∈HashTail) (hp : p∈V0)
    (hz : hash∉z) (he : p++[hash]++q=w++y++z) :
    p=w := by
  obtain ⟨blocks,hblocks,hy⟩ := hy
  cases blocks with
  | nil =>
    have hy' : y=[] := by simpa using hy
    have hm : hash∈p++[hash]++q := by simp
    rw [he,hy'] at hm
    simp [List.mem_append,hash_free_V0 w hw,hz] at hm
  | cons v vs =>
    have hy' : y=[hash]++(v++(vs.map (fun x => hash::x)).flatten) := by
      simpa using hy
    have he' : p++[hash]++q =
        w++[hash]++((v++(vs.map (fun x => hash::x)).flatten)++z) := by
      rw [he,hy']
      simp only [List.append_assoc]
    exact (separator_split hash p q w _ (hash_free_V0 p hp)
      (hash_free_V0 w hw) he').1

theorem V0_suffix_last (p z q : Word Letter) (m : Letter)
    (hz : z∈V0) (hne : z≠[])
    (he : p++z=q++[m]) : m=a ∨ m=b := by
  have hlen : ([m] : Word Letter).length ≤ z.length := by
    have hp : 0<z.length := by
      by_contra h
      exact hne (List.length_eq_zero_iff.mp (by omega))
    simpa using (Nat.succ_le_of_lt hp)
  obtain ⟨u,hu,_⟩ := append_suffix_compare he.symm hlen
  exact hz m (by rw [hu]; simp)

theorem percent_suffix_excluded (p z q : Word Letter) (l : Nat)
    (hz : z∈V0) (hne : z≠[])
    (he : p++z=q++[percent]++powWord f l) : False := by
  cases l with
  | zero =>
    have h := V0_suffix_last p z q percent hz hne
      (by simpa [powWord] using he)
    rcases h with h | h <;> cases h
  | succ l =>
    have hf : powWord f (l+1)=powWord f l++[f] := by
      simp [powWord,List.replicate_add]
    rw [hf] at he
    have h := V0_suffix_last p z (q++[percent]++powWord f l) f hz hne
      (by simpa only [List.append_assoc] using he)
    rcases h with h | h <;> cases h

theorem nonempty_V0_suffix_L123 (p z : Word Letter) (hz : z∈V0)
    (hne : z≠[]) (hw : p++z∈Lprime) : p++z∈L123 := by
  change p++z∈(L123∪L4)∪L5 at hw
  rcases hw with (h | h) | h
  · exact h
  · obtain ⟨v,hv,t,ht,k,l,he⟩ := h
    exact False.elim (percent_suffix_excluded p z
      (v++[dollar]++t++powWord c k) l hz hne he)
  · obtain ⟨v,hv,t,ht,i,j,k,l,hjk,he⟩ := h
    exact False.elim (percent_suffix_excluded p z
      (v++powWord c i++powWord d i++powWord e j++t++powWord c k)
      l hz hne he)

theorem L2_initial_inequality (p q : Word Letter) (hp : p∈V0)
    (hw : p++[hash]++q∈L2) : p.count b≤p.count a := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,hle,he⟩ := hw
  let tail := powWord c i++powWord d i++powWord e j++z
  have ht : hash∉tail := by
    simp [tail,powWord,List.mem_append,hash_free_V0 z hz]
  have h := hash_initial_block w y tail p q hw hy hp ht
    (by simpa only [tail,List.append_assoc] using he)
  rw [h]
  exact hle

theorem L3_initial_inequality (p q : Word Letter) (hp : p∈V0)
    (hw : p++[hash]++q∈L3) : p.count a≤p.count b := by
  obtain ⟨w,hw,y,hy,z,hz,i,j,hle,he⟩ := hw
  let tail := powWord c i++powWord d j++powWord e j++z
  have ht : hash∉tail := by
    simp [tail,powWord,List.mem_append,hash_free_V0 z hz]
  have h := hash_initial_block w y tail p q hw hy hp ht
    (by simpa only [tail,List.append_assoc] using he)
  rw [h]
  exact hle

theorem completion_a_heavy (w z x : Word Letter) (m : Nat)
    (hw : w∈V0) (hz : z∈V0) (hne : z≠[])
    (hgt : w.count b < w.count a)
    (h : w++[hash]++powWord a m++x++z∈Lprime) :
    w++[hash]++powWord a m++x++z∈L1∪L2 := by
  have h' := nonempty_V0_suffix_L123 _ z hz hne h
  change w++[hash]++powWord a m++x++z∈(L1∪L2)∪L3 at h'
  rcases h' with h | h
  · exact h
  · have hh := L3_initial_inequality w (powWord a m++x++z) hw
      (by simpa only [List.append_assoc] using h)
    omega

theorem completion_b_heavy (w z x : Word Letter) (m : Nat)
    (hw : w∈V0) (hz : z∈V0) (hne : z≠[])
    (hgt : w.count a < w.count b)
    (h : w++[hash]++powWord a m++x++z∈Lprime) :
    w++[hash]++powWord a m++x++z∈L1∪L3 := by
  have h' := nonempty_V0_suffix_L123 _ z hz hne h
  change w++[hash]++powWord a m++x++z∈(L1∪L2)∪L3 at h'
  rcases h' with (h | h) | h
  · exact Or.inl h
  · have hh := L2_initial_inequality w (powWord a m++x++z) hw
      (by simpa only [List.append_assoc] using h)
    omega
  · exact Or.inr h

end KuriyamaMathlib.WeakFCPWitness
