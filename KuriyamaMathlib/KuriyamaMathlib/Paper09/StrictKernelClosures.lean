import KuriyamaMathlib.Paper09.StrictKernelWitness
import KuriyamaMathlib.Core.WordCuts

/-! Exact distributions and singleton closures of the two marker words
in prop:strict-kernel. The proof is elementary cancellation of a unique
marker and the imbalance of the two homogeneous blocks. -/
namespace KuriyamaMathlib

theorem unique_marker_cut {α : Type} {c : α} {u v p q : Word α}
    (h : u++[c]++v=p++[c]++q) (hp : c ∉ p) (hq : c ∉ q) :
    u=p ∧ v=q := by
  have h' : u++(c::v)=p++(c::q) := by simpa only [List.append_assoc,List.singleton_append] using h
  by_cases hle : p.length ≤ u.length
  · obtain ⟨t,ht,he⟩ := append_prefix_compare h' hle
    cases t with
    | nil =>
      exact ⟨by simpa using ht,(List.cons.inj (by simpa using he : c::q=c::v)).2.symm⟩
    | cons a t =>
      have hv : c::q=a::(t++c::v) := he
      have hv' := (List.cons.inj hv).2
      exact False.elim (hq (by rw [hv']; simp))
  · obtain ⟨t,ht,he⟩ := append_prefix_compare h'.symm (by omega)
    cases t with
    | nil =>
      exact ⟨by simpa using ht.symm,(List.cons.inj (by simpa using he : c::v=c::q)).2⟩
    | cons a t =>
      have hv : c::v=a::(t++c::q) := he
      have ha := (List.cons.inj hv).1
      exact False.elim (hp (by rw [ht,← ha]; simp))

namespace KernelWitness
open Letter

theorem block_shift (p m n q : Nat) :
    apow p++block m n++bpow q=block (p+m) (n+q) := by
  simp only [block,apow,bpow,replicate_add',List.append_assoc]

theorem markedBlock_shift (c : Letter) (p m n q : Nat) :
    apow p++markedBlock c m n++bpow q=markedBlock c (p+m) (n+q) := by
  simp only [markedBlock,apow,bpow,replicate_add',List.append_assoc]

theorem marker_not_block (c : Letter) (hc : c=y ∨ c=z) (m n : Nat) :
    c ∉ block m n := by
  rcases hc with rfl | rfl <;> simp [block,apow,bpow,List.mem_append,List.mem_replicate]

theorem marker_not_other (m n : Nat) : y ∉ markedBlock z m n ∧ z ∉ markedBlock y m n := by
  simp [markedBlock,apow,bpow,List.mem_append,List.mem_replicate]

theorem markedBlock_same_marker (c : Letter) (hc : c=y ∨ c=z)
    {m n p q : Nat} (he : markedBlock c m n=markedBlock c p q) :
    m=p ∧ n=q := by
  have h1 : c ∉ apow p := by rcases hc with rfl | rfl <;> simp [apow,List.mem_replicate]
  have h2 : c ∉ bpow q := by rcases hc with rfl | rfl <;> simp [bpow,List.mem_replicate]
  obtain ⟨hA,hB⟩ := unique_marker_cut he h1 h2
  exact ⟨by simpa [apow] using congrArg List.length hA,
    by simpa [bpow] using congrArg List.length hB⟩

theorem z_context_iff (u v : Word Letter) :
    u++[z]++v ∈ LK ↔ ∃ p q : Nat, q≤p ∧ u=apow p ∧ v=bpow q := by
  constructor
  · intro h
    have hz : z ∈ u++[z]++v := by simp
    rcases h with (⟨m,n,hm,he⟩ | ⟨m,n,hm,he⟩) | (⟨m,n,hm,he⟩ | ⟨m,n,hm,he⟩)
    · exact False.elim (marker_not_block z (Or.inr rfl) m n (he ▸ hz))
    · obtain ⟨hp,hq⟩ := unique_marker_cut he
        (by simp [apow,List.mem_replicate]) (by simp [bpow,List.mem_replicate])
      exact ⟨m,n,hm,hp,hq⟩
    · exact False.elim (marker_not_block z (Or.inr rfl) m n (he ▸ hz))
    · exact False.elim ((marker_not_other m n).2 (he ▸ hz))
  · rintro ⟨p,q,h,rfl,rfl⟩
    exact Or.inl (Or.inr ⟨p,q,h,rfl⟩)

theorem y_context_iff (u v : Word Letter) :
    u++[y]++v ∈ LK ↔ ∃ p q : Nat, p≤q ∧ u=apow p ∧ v=bpow q := by
  constructor
  · intro h
    have hy : y ∈ u++[y]++v := by simp
    rcases h with (⟨m,n,hm,he⟩ | ⟨m,n,hm,he⟩) | (⟨m,n,hm,he⟩ | ⟨m,n,hm,he⟩)
    · exact False.elim (marker_not_block y (Or.inl rfl) m n (he ▸ hy))
    · exact False.elim ((marker_not_other m n).1 (he ▸ hy))
    · exact False.elim (marker_not_block y (Or.inl rfl) m n (he ▸ hy))
    · obtain ⟨hp,hq⟩ := unique_marker_cut he
        (by simp [apow,List.mem_replicate]) (by simp [bpow,List.mem_replicate])
      exact ⟨m,n,hm,hp,hq⟩
  · rintro ⟨p,q,h,rfl,rfl⟩
    exact Or.inr (Or.inr ⟨p,q,h,rfl⟩)

theorem z_markedBlock_iff (m n : Nat) :
    markedBlock z m n ∈ LK ↔ n ≤ m := by
  change apow m++[z]++bpow n ∈ LK ↔ _
  rw [z_context_iff]
  constructor
  · rintro ⟨p,q,h,hp,hq⟩
    have h1 : m=p := by simpa [apow] using congrArg List.length hp
    have h2 : n=q := by simpa [bpow] using congrArg List.length hq
    omega
  · intro h
    exact ⟨m,n,h,rfl,rfl⟩

theorem y_markedBlock_iff (m n : Nat) :
    markedBlock y m n ∈ LK ↔ m ≤ n := by
  change apow m++[y]++bpow n ∈ LK ↔ _
  rw [y_context_iff]
  constructor
  · rintro ⟨p,q,h,hp,hq⟩
    have h1 : m=p := by simpa [apow] using congrArg List.length hp
    have h2 : n=q := by simpa [bpow] using congrArg List.length hq
    omega
  · intro h
    exact ⟨m,n,h,rfl,rfl⟩

theorem frames_z_iff (c : Context Letter) :
    c ∈ frames LK {([z] : Word Letter)} ↔
      ∃ p q : Nat, q≤p ∧ c.1=apow p ∧ c.2=bpow q := by
  constructor
  · intro h
    exact (z_context_iff _ _).mp (h [z] (by simp))
  · intro h w hw
    have he : w=[z] := hw
    rw [he]
    exact (z_context_iff _ _).mpr h

theorem frames_y_iff (c : Context Letter) :
    c ∈ frames LK {([y] : Word Letter)} ↔
      ∃ p q : Nat, p≤q ∧ c.1=apow p ∧ c.2=bpow q := by
  constructor
  · intro h
    exact (y_context_iff _ _).mp (h [y] (by simp))
  · intro h w hw
    have he : w=[y] := hw
    rw [he]
    exact (y_context_iff _ _).mpr h

theorem singleton_z_closure : closure LK {([z] : Word Letter)} = Lplus := by
  apply Set.Subset.antisymm
  · intro w hw
    have hz : ([z] : Word Letter) ∈ LK := Or.inl (Or.inr ⟨0,0,by omega,rfl⟩)
    rcases closure_singleton_subset_language LK [z] hz hw with hp | hn
    · exact hp
    · rcases hn with ⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩
      · have hc : (apow (n-m),bpow 0) ∈ frames LK {([z] : Word Letter)} :=
          (frames_z_iff _).mpr ⟨n-m,0,by omega,rfl,rfl⟩
        have hb := hw _ hc
        change apow (n-m)++block m n++bpow 0 ∈ LK at hb
        rw [block_shift,Nat.add_zero,show n-m+m=n by omega] at hb
        exact False.elim (diagonal_not_LK n hb)
      · have hc : (apow (n-m+1),bpow 0) ∈ frames LK {([z] : Word Letter)} :=
          (frames_z_iff _).mpr ⟨n-m+1,0,by omega,rfl,rfl⟩
        have hb := hw _ hc
        change apow (n-m+1)++markedBlock y m n++bpow 0 ∈ LK at hb
        rw [markedBlock_shift,Nat.add_zero,y_markedBlock_iff] at hb
        omega
  · intro w hw c hc
    obtain ⟨p,q,hpq,hp,hq⟩ := (frames_z_iff c).mp hc
    rw [hp,hq]
    rcases hw with ⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩
    · rw [block_shift]
      exact P_subset_LK ⟨p+m,n+q,by omega,rfl⟩
    · rw [markedBlock_shift]
      exact (z_markedBlock_iff _ _).mpr (by omega)

theorem singleton_y_closure : closure LK {([y] : Word Letter)} = Lminus := by
  apply Set.Subset.antisymm
  · intro w hw
    have hy : ([y] : Word Letter) ∈ LK := Or.inr (Or.inr ⟨0,0,by omega,rfl⟩)
    rcases closure_singleton_subset_language LK [y] hy hw with hp | hn
    · rcases hp with ⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩
      · have hc : (apow 0,bpow (m-n)) ∈ frames LK {([y] : Word Letter)} :=
          (frames_y_iff _).mpr ⟨0,m-n,by omega,rfl,rfl⟩
        have hb := hw _ hc
        change apow 0++block m n++bpow (m-n) ∈ LK at hb
        rw [block_shift,Nat.zero_add,show n+(m-n)=m by omega] at hb
        exact False.elim (diagonal_not_LK m hb)
      · have hc : (apow 0,bpow (m-n+1)) ∈ frames LK {([y] : Word Letter)} :=
          (frames_y_iff _).mpr ⟨0,m-n+1,by omega,rfl,rfl⟩
        have hb := hw _ hc
        change apow 0++markedBlock z m n++bpow (m-n+1) ∈ LK at hb
        rw [markedBlock_shift,Nat.zero_add,z_markedBlock_iff] at hb
        omega
    · exact hn
  · intro w hw c hc
    obtain ⟨p,q,hpq,hp,hq⟩ := (frames_y_iff c).mp hc
    rw [hp,hq]
    rcases hw with ⟨m,n,hm,rfl⟩ | ⟨m,n,hm,rfl⟩
    · rw [block_shift]
      exact P_subset_LK ⟨p+m,n+q,by omega,rfl⟩
    · rw [markedBlock_shift]
      exact (y_markedBlock_iff _ _).mpr (by omega)

end KernelWitness
end KuriyamaMathlib
