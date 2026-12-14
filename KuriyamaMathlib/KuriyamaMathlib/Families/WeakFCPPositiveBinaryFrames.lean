import KuriyamaMathlib.Families.WeakFCPPositiveBlockCuts

/-! The two binary-prefix frame tests: a final cd selects L2,
whereas a final ade selects L3. Both conclusions recover the
entire V prefix and its first-block inequality. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter
open PositiveNT

def FirstGE (x : Word Letter) : Prop :=
  ∃ w∈V0, ∃ y∈HashTail, x=w++y ∧ w.count b≤w.count a

def FirstLE (x : Word Letter) : Prop :=
  ∃ w∈V0, ∃ y∈HashTail, x=w++y ∧ w.count a≤w.count b

theorem firstGE_V {x : Word Letter} (h : FirstGE x) : x∈V := by
  obtain ⟨w,hw,y,hy,rfl,_⟩ := h
  exact V_append _ _ (V0_subset_V hw) (hashTail_subset_V hy)

theorem firstLE_V {x : Word Letter} (h : FirstLE x) : x∈V := by
  obtain ⟨w,hw,y,hy,rfl,_⟩ := h
  exact V_append _ _ (V0_subset_V hw) (hashTail_subset_V hy)

theorem cd_suffix_iff (x : Word Letter) :
    x++[c,d]∈Lplus ↔ FirstGE x := by
  constructor
  · intro h
    have h23 := cde_final_L23 (x++[c]) d (Or.inr (Or.inl rfl))
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)
    rcases h23 with h2 | h3
    · obtain ⟨w,hw,y,hy,z,hz,i,j,hge,he⟩ := h2
      have hz' : z=[] := by
        by_contra hn
        have hh := V0_suffix_last (w++y++powWord c i++powWord d i++powWord e j) z
          (x++[c]) d hz hn he.symm
        rcases hh with hh | hh <;> cases hh
      subst z
      have hj : j=0 := by
        cases j with
        | zero => rfl
        | succ j =>
          rw [powWord_snoc e j] at he
          have hh : (x++[c])++[d]=(w++y++powWord c i++powWord d i++powWord e j)++[e] := by
            simpa only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using he
          cases last_letter_eq hh
      subst j
      have hcut : (x++[c])++[d]=w++y++powWord c i++powWord d i := by
        simpa [powWord] using he
      cases i with
      | zero =>
        have hm : d∈w++y := by rw [← (show (x++[c])++[d]=w++y from by simpa [powWord] using hcut)]; simp
        exact False.elim (V_excludes (V_append _ _ (V0_subset_V hw) (hashTail_subset_V hy))
          d (by decide) (by decide) (by decide) hm)
      | succ i =>
        rw [powWord_snoc d i] at hcut
        have hc : x++[c]=w++y++powWord c (i+1)++powWord d i :=
          cancel_last_same d (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcut)
        cases i with
        | zero =>
          have hh : x++[c]=(w++y)++[c] := by simpa [powWord] using hc
          exact ⟨w,hw,y,hy,cancel_last_same c hh,hge⟩
        | succ i =>
          rw [powWord_snoc d i] at hc
          cases last_letter_eq (show x++[c]=(w++y++powWord c (i+2)++powWord d i)++[d] from
            by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc)
    · obtain ⟨w,hw,y,hy,z,hz,i,j,hle,he⟩ := h3
      have hz' : z=[] := by
        by_contra hn
        have hh := V0_suffix_last (w++y++powWord c i++powWord d j++powWord e j) z
          (x++[c]) d hz hn he.symm
        rcases hh with hh | hh <;> cases hh
      subst z
      cases j with
      | zero =>
        have hh : (x++[c])++[d]=w++y++powWord c i := by simpa [powWord] using he
        have hm : d∈w++y++powWord c i := by rw [← hh]; simp
        simp [List.mem_append,powWord,
          V_excludes (V0_subset_V hw) d (by decide) (by decide) (by decide),
          V_excludes (hashTail_subset_V hy) d (by decide) (by decide) (by decide)] at hm
      | succ j =>
        rw [powWord_snoc e j] at he
        cases last_letter_eq (show (x++[c])++[d]=(w++y++powWord c i++powWord d (j+1)++powWord e j)++[e] from
          by simpa only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using he)
  · rintro ⟨w,hw,y,hy,rfl,hge⟩
    have h2 : (w++y)++[c,d]∈L2 :=
      ⟨w,hw,y,hy,[],by simp [V0],1,0,hge,by simp [powWord,List.append_assoc]⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))

theorem binary_de_suffix_iff (x : Word Letter) (s : Letter)
    (hs : s=a ∨ s=b ∨ s=hash) :
    x++[s,d,e]∈Lplus ↔ FirstLE (x++[s]) := by
  constructor
  · intro h
    have h23 := cde_final_L23 (x++[s,d]) e (Or.inr (Or.inr rfl))
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)
    rcases h23 with h2 | h3
    · obtain ⟨w,hw,y,hy,z,hz,i,j,hge,he⟩ := h2
      have hz' : z=[] := by
        by_contra hn
        have hh := V0_suffix_last (w++y++powWord c i++powWord d i++powWord e j) z
          (x++[s,d]) e hz hn he.symm
        rcases hh with hh | hh <;> cases hh
      subst z
      cases j with
      | zero =>
        have hm : e∈(x++[s,d])++[e] := by simp
        rw [he] at hm
        simp [powWord,List.mem_append,
          V_excludes (V0_subset_V hw) e (by decide) (by decide) (by decide),
          V_excludes (hashTail_subset_V hy) e (by decide) (by decide) (by decide)] at hm
      | succ j =>
        rw [powWord_snoc e j] at he
        have hc : (x++[s])++[d]=w++y++powWord c i++powWord d i++powWord e j :=
          cancel_last_same e (by simpa only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using he)
        cases j with
        | succ j =>
          rw [powWord_snoc e j] at hc
          cases last_letter_eq (show (x++[s])++[d]=(w++y++powWord c i++powWord d i++powWord e j)++[e] from
            by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc)
        | zero =>
          have hc0 : (x++[s])++[d]=w++y++powWord c i++powWord d i := by
            simpa only [show powWord e 0=[] from rfl,List.append_nil] using hc
          cases i with
          | zero =>
            have hh : d∈w++y := by
              have he' : (x++[s])++[d]=w++y := by simpa [powWord] using hc0
              rw [← he']; simp
            exact False.elim (V_excludes (V_append _ _ (V0_subset_V hw) (hashTail_subset_V hy))
              d (by decide) (by decide) (by decide) hh)
          | succ i =>
            have he' : (x++[s])++[d]=(w++y++powWord c (i+1)++powWord d i)++[d] := by
              simpa only [powWord_snoc d i,List.append_assoc] using hc0
            have ha := cancel_last_same d he'
            cases i with
            | zero =>
              have hsc := last_letter_eq (show x++[s]=(w++y)++[c] from by simpa [powWord] using ha)
              rcases hs with rfl | rfl | rfl <;> cases hsc
            | succ i =>
              rw [powWord_snoc d i] at ha
              have hsd := last_letter_eq (show x++[s]=(w++y++powWord c (i+2)++powWord d i)++[d] from
                by simpa only [List.append_assoc,List.cons_append,List.nil_append] using ha)
              rcases hs with rfl | rfl | rfl <;> cases hsd
    · obtain ⟨w,hw,y,hy,z,hz,i,j,hle,he⟩ := h3
      have hz' : z=[] := by
        by_contra hn
        have hh := V0_suffix_last (w++y++powWord c i++powWord d j++powWord e j) z
          (x++[s,d]) e hz hn he.symm
        rcases hh with hh | hh <;> cases hh
      subst z
      cases j with
      | zero =>
        have hm : e∈(x++[s,d])++[e] := by simp
        rw [he] at hm
        simp [powWord,List.mem_append,
          V_excludes (V0_subset_V hw) e (by decide) (by decide) (by decide),
          V_excludes (hashTail_subset_V hy) e (by decide) (by decide) (by decide)] at hm
      | succ j =>
        rw [powWord_snoc e j] at he
        have hc : (x++[s])++[d]=w++y++powWord c i++powWord d (j+1)++powWord e j :=
          cancel_last_same e (by simpa only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using he)
        cases j with
        | succ j =>
          rw [powWord_snoc e j] at hc
          cases last_letter_eq (show (x++[s])++[d]=(w++y++powWord c i++powWord d (j+2)++powWord e j)++[e] from
            by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc)
        | zero =>
          have hh : x++[s]=w++y++powWord c i := cancel_last_same d
            (by simpa [powWord,List.append_assoc] using hc)
          cases i with
          | zero => exact ⟨w,hw,y,hy,by simpa [powWord] using hh,hle⟩
          | succ i =>
            rw [powWord_snoc c i] at hh
            have hsc := last_letter_eq (show x++[s]=(w++y++powWord c i)++[c] from
              by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh)
            rcases hs with rfl | rfl | rfl <;> cases hsc
  · rintro ⟨w,hw,y,hy,he,hle⟩
    have h3 : (x++[s])++[d,e]∈L3 :=
      ⟨w,hw,y,hy,[],by simp [V0],0,1,hle,by rw [he]; simp [powWord,List.append_assoc]⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3))))


theorem firstGE_at_hash (p v : Word Letter) (hp : p∈V0)
    (h : FirstGE (p++[hash]++v)) : p.count b≤p.count a := by
  obtain ⟨w,hw,y,hy,he,hge⟩ := h
  have h' := hash_initial_block w y [] p v hw hy hp (by simp)
    (by simpa using he)
  rw [h']
  exact hge

theorem firstLE_at_hash (p v : Word Letter) (hp : p∈V0)
    (h : FirstLE (p++[hash]++v)) : p.count a≤p.count b := by
  obtain ⟨w,hw,y,hy,he,hle⟩ := h
  have h' := hash_initial_block w y [] p v hw hy hp (by simp)
    (by simpa using he)
  rw [h']
  exact hle

theorem firstLE_binary (x : Word Letter) (hx : x∈V0)
    (h : FirstLE x) : x.count a≤x.count b := by
  obtain ⟨w,hw,y,hy,he,hle⟩ := h
  obtain ⟨blocks,hblocks,hy⟩ := hy
  cases blocks with
  | nil =>
    have hy' : y=[] := by simpa using hy
    simpa [he,hy'] using hle
  | cons v vs =>
    have hm : hash∈x := by rw [he,hy]; simp
    exact False.elim (hash_free_V0 x hx hm)

theorem firstGE_binary (x : Word Letter) (hx : x∈V0)
    (h : FirstGE x) : x.count b≤x.count a := by
  obtain ⟨w,hw,y,hy,he,hge⟩ := h
  obtain ⟨blocks,hblocks,hy⟩ := hy
  cases blocks with
  | nil =>
    have hy' : y=[] := by simpa using hy
    simpa [he,hy'] using hge
  | cons v vs =>
    have hm : hash∈x := by rw [he,hy]; simp
    exact False.elim (hash_free_V0 x hx hm)

end KuriyamaMathlib.WeakFCPWitness
