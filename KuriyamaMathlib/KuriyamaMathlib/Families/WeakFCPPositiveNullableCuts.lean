import KuriyamaMathlib.Families.WeakFCPPositiveMirrorFrames

/-! Protected cuts for the appendix's nullable-context claim.
The fixed hash is the last symbol of the V prefix; the next
symbol is c. The fixed a follows the c/d/e block. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter

theorem protected_hash_prefix (p v rest mid : Word Letter)
    (hv : v∈V) (hm : hash∉mid)
    (he : (p++[hash])++(c::rest)=v++mid) :
    v=p++[hash] ∧ mid=c::rest := by
  by_cases hlen : (p++[hash]).length≤v.length
  · obtain ⟨u,hu,hr⟩ := append_prefix_compare he.symm hlen
    cases u with
    | nil => exact ⟨by simpa using hu,by simpa using hr.symm⟩
    | cons s u =>
      have hs : s=c := (List.cons.inj hr).1.symm
      have hmem : s∈v := by rw [hu]; simp
      exact False.elim (V_excludes hv c (by decide) (by decide) (by decide) (hs ▸ hmem))
  · obtain ⟨u,hu,hr⟩ := append_prefix_compare he (by omega : v.length≤(p++[hash]).length)
    have hun : u≠[] := by
      intro h
      simp [h] at hu
      simp [hu] at hlen
    have hpos : 0<u.length := by
      by_contra hn
      exact hun (List.length_eq_zero_iff.mp (by omega))
    obtain ⟨z,hz,_⟩ := append_suffix_compare hu (by simpa using hpos : ([hash] : Word Letter).length≤u.length)
    have hh : hash∈mid := by rw [hr,hz]; simp
    exact False.elim (hm hh)

/-- Equal initial runs, stopped by a symbol different from the
run letter. The remaining tails need not belong to a language. -/
theorem protected_run_cut (s : Letter) (n m : Nat) (x y : Word Letter)
    (hx : s∉x) (hy : s∉y)
    (he : powWord s n++x=powWord s m++y) : n=m ∧ x=y := by
  have hc := congrArg (fun w : Word Letter => w.count s) he
  simp only [List.count_append,pow_count_same,List.count_eq_zero.mpr hx,
    List.count_eq_zero.mpr hy,Nat.add_zero] at hc
  subst m
  exact ⟨rfl,List.append_cancel_left he⟩

/-- A run may be followed by an arbitrary suffix, provided its
first letter is not the run letter. -/
theorem protected_run_first_cut (s t : Letter) (n m : Nat)
    (x y : Word Letter) (hst : s≠t) (hy : s∉y)
    (he : powWord s n++(t::x)=powWord s m++y) :
    n=m ∧ t::x=y := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl,he⟩
    | succ m =>
      have hh : t::x=s::(powWord s m++y) := he
      exact False.elim (hst (List.cons.inj hh).1.symm)
  | succ n ih =>
    cases m with
    | zero =>
      have hh : s∈y := by rw [← he]; simp [powWord,List.replicate_succ]
      exact False.elim (hy hh)
    | succ m =>
      have hh : s::(powWord s n++t::x)=s::(powWord s m++y) := he
      obtain ⟨hn,hxy⟩ := ih m (List.cons.inj hh).2
      exact ⟨congrArg Nat.succ hn,hxy⟩

theorem L23_probe_cut (p q : Word Letter) (n t : Nat) (hn : 0<n)
    (h : p++([hash,c]++powWord d n++powWord e t++[a])++q∈L2∪L3) :
    p∈V ∧ q∈V0 := by
  have aux : ∀ v z : Word Letter, ∀ i j k : Nat,
      v∈V → z∈V0 →
      p++([hash,c]++powWord d n++powWord e t++[a])++q=
        v++powWord c i++powWord d j++powWord e k++z → p∈V ∧ q∈V0 := by
    intro v z i j k hv hz he
    have he' : (p++[hash])++(c::(powWord d n++powWord e t++a::q))=
        v++(powWord c i++powWord d j++powWord e k++z) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    have hm : hash∉powWord c i++powWord d j++powWord e k++z := by
      simp [List.mem_append,powWord,hash_free_V0 z hz]
    obtain ⟨hv',hmid⟩ := protected_hash_prefix p v _ _ hv hm he'
    have hp : p∈V := V_left_of_append (hv' ▸ hv)
    have hcore : powWord c 1++(powWord d n++powWord e t++a::q)=
        powWord c i++(powWord d j++powWord e k++z) := by
      simpa only [List.append_assoc] using hmid.symm
    obtain ⟨r,hr⟩ : ∃ r, n=r+1 := ⟨n-1,by omega⟩
    subst n
    have hc : c∉powWord d j++powWord e k++z := by
      simp [List.mem_append,powWord,V_excludes (V0_subset_V hz) c (by decide) (by decide) (by decide)]
    obtain ⟨hi,hd⟩ := protected_run_first_cut c d 1 i
      (powWord d r++powWord e t++a::q) (powWord d j++powWord e k++z) (by decide) hc hcore
    have hD : d∉powWord e k++z := by
      simp [List.mem_append,powWord,V_excludes (V0_subset_V hz) d (by decide) (by decide) (by decide)]
    have hdd : powWord d (r+1)++(powWord e t++a::q)=powWord d j++(powWord e k++z) := by
      simpa only [powWord,List.replicate_succ,List.cons_append,List.append_assoc] using hd
    -- Compare d runs directly by their first non-d letter.
    have hdcut : r+1=j ∧ powWord e t++a::q=powWord e k++z := by
      cases t with
      | zero =>
        simpa only [powWord,List.replicate_zero,List.nil_append] using
          protected_run_first_cut d a (r+1) j q (powWord e k++z) (by decide) hD
            (by simpa only [powWord,List.replicate_zero,List.nil_append] using hdd)
      | succ t =>
        exact protected_run_first_cut d e (r+1) j (powWord e t++a::q)
          (powWord e k++z) (by decide) hD hdd
    have hE : e∉z := V_excludes (V0_subset_V hz) e (by decide) (by decide) (by decide)
    obtain ⟨_,hza⟩ := protected_run_first_cut e a t k q z (by decide) hE hdcut.2
    exact ⟨hp,fun s hs => hz s (by rw [← hza]; exact List.mem_cons_of_mem _ hs)⟩
  rcases h with h | h
  · obtain ⟨w,hw,y,hy,z,hz,i,j,_,he⟩ := h
    exact aux (w++y) z i i j (V_append _ _ (V0_subset_V hw) (hashTail_subset_V hy)) hz he
  · obtain ⟨w,hw,y,hy,z,hz,i,j,_,he⟩ := h
    exact aux (w++y) z i j j (V_append _ _ (V0_subset_V hw) (hashTail_subset_V hy)) hz he

end KuriyamaMathlib.WeakFCPWitness
