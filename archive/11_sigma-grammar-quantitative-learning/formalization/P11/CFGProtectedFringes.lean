import P11.CFGIndependentMarks

/-! Protect literal fringe letters before shortening a gap.
A protected position is an actual leaf marked with an identity
replacement, rather than a new terminal or a standalone derivation
for the entire fringe. -/

namespace P11.FixedTyping.BinaryCFG.Mark

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

theorem terminal_at_position (p : Parse G X) (i : ℕ) (hi : i<p.yield.length) :
    ∃ (Y : N) (a : A) (h : G.terminal Y a) (c : ParseContext G Y X),
      c.plug (.leaf h)=p ∧ c.prefixWord.length=i := by
  induction p generalizing i with
  | @leaf Y a h =>
    have he : i=0 := by simpa [Parse.yield] using hi
    exact ⟨Y,a,h,.hole,rfl,he.symm⟩
  | unit hu p ih =>
    have hp : i<p.yield.length := hi
    obtain ⟨Y,a,h,c,h₁,h₂⟩ := ih i hp
    exact ⟨Y,a,h,.unit hu c,by simp [ParseContext.plug,h₁],h₂⟩
  | fork hf p q ihp ihq =>
    by_cases hp : i<p.yield.length
    · obtain ⟨Y,a,h,c,h₁,h₂⟩ := ihp i hp
      exact ⟨Y,a,h,.left hf c q,by simp [ParseContext.plug,h₁],h₂⟩
    · have hq : i-p.yield.length<q.yield.length := by
        simp only [Parse.yield,List.length_append] at hi
        omega
      obtain ⟨Y,a,h,c,h₁,h₂⟩ := ihq (i-p.yield.length) hq
      refine ⟨Y,a,h,.right hf p c,by simp [ParseContext.plug,h₁],?_⟩
      simp only [ParseContext.prefixWord,List.length_append,h₂]
      omega

theorem exists_unchanged_leaf (p : Parse G X) (i : ℕ) (hi : i<p.yield.length) :
    ∃ (x : Located G) (m : Mark G p), m.locations 0=[x] ∧
      x.1=i ∧ x.width=1 ∧ x.2.word true=x.2.word false := by
  obtain ⟨Y,a,h,c,he,hi'⟩ := terminal_at_position p i hi
  subst p
  refine ⟨(i,⟨Y,⟨.leaf h,.leaf h⟩⟩),locate (.leaf h) (.leaf h) c,?_,rfl,rfl,rfl⟩
  simp only [locate_exact,Nat.zero_add,hi']

/-- Merge original sites with individual protected leaf positions.
The old site alternatives and the protected identity alternatives
are represented in the exact same replay plan. -/
theorem protect_positions {p : Parse G X} (m : Mark G p)
    (positions : List ℕ) (horder : positions.Pairwise (· < ·))
    (hbound : ∀ i∈positions, i<p.yield.length)
    (hout : ∀ i∈positions, ∀ x∈m.locations 0,
      x.1+x.width ≤ i ∨ i+1 ≤ x.1) :
    ∃ (w : Mark G p) (extras : List (Located G)),
      extras.map Prod.fst=positions ∧
      (∀ z∈extras, z.width=1 ∧ z.2.word true=z.2.word false) ∧
      ∀ z, z∈w.locations 0 ↔ z∈m.locations 0 ∨ z∈extras := by
  induction positions with
  | nil => exact ⟨m,[],rfl,by simp,by simp⟩
  | cons i is ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp horder
    obtain ⟨w,ls,hl,hw,hmem⟩ := ih h₂
      (fun i hi => hbound i (List.mem_cons_of_mem _ hi))
      (fun i hi => hout i (List.mem_cons_of_mem _ hi))
    obtain ⟨x,one,hOne,hi,hwidth,hword⟩ := exists_unchanged_leaf p i (hbound i List.mem_cons_self)
    obtain ⟨merged,hMerged⟩ := merge_locations one w 0 (by
      intro u hu y hy
      rw [hOne] at hu
      obtain rfl := List.mem_singleton.mp hu
      rcases (hmem y).mp hy with hm | hs
      · rcases hout i List.mem_cons_self y hm with h | h
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      · have hh : y.1∈is := by rw [← hl]; exact List.mem_map.mpr ⟨y,hs,rfl⟩
        have hp := h₁ _ hh
        exact Or.inl (by omega))
    refine ⟨merged,x::ls,by simp only [List.map_cons,hi,hl],?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hwidth,hword⟩
      · exact hw z hz
    · intro z
      rw [hMerged,hOne,hmem]
      simp only [List.mem_cons,List.mem_singleton]
      tauto

end P11.FixedTyping.BinaryCFG.Mark
