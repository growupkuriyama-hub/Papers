import P11.CFGSeedLayout
import P11.ResidueInterval
import P11.AlignedBlockCells

/-! A genuine multi-occurrence contraction. Replacements at a marked
antichain preserve the literal fringes exactly, while a pigeonhole
collision chooses a strictly positive length saving modulo D. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

def Slot.saving (s : Slot G) : ℕ :=
  s.2.before.yield.length - s.2.after.yield.length

private theorem slot_length_saved (s : Slot G) (h : s.2.after.yield.length≤s.2.before.yield.length)
    (pick : Bool) :
    (s.word pick).length + (if pick then s.saving else 0) = (s.word false).length := by
  cases pick
  · simp
  · simp [Slot.word,Swap.choose,Slot.saving,Nat.add_sub_of_le h]

namespace Layout

theorem seedBody_add_savings (xs : List (Frame G)) (f : ℕ → Bool) (i : ℕ)
    (h : ∀ z ∈ xs, z.2.2.after.yield.length≤z.2.2.before.yield.length) :
    (seedBody f xs i).length + indexedSum f (xs.map (fun z => z.2.saving)) i =
      (seedBody (fun _ => false) xs i).length := by
  induction xs generalizing i with
  | nil => simp [seedBody,indexedSum]
  | cons z zs ih =>
    have h₁ := slot_length_saved z.2 (h z (by simp)) (f i)
    have h₂ := ih (i+1) (fun x hx => h x (by simp [hx]))
    simp only [seedBody,List.length_append,List.map_cons,indexedSum]
    omega

theorem seedWord_add_savings (w : Layout G) (f : ℕ → Bool) (i : ℕ)
    (h : ∀ s ∈ w.anchors, s.2.after.yield.length≤s.2.before.yield.length) :
    (w.seedWord f i).length + indexedSum f (w.anchors.map Slot.saving) i =
      (w.seedWord (fun _ => false) i).length := by
  have h₁ := slot_length_saved w.first (h _ (by simp [anchors])) (f i)
  have h₂ := seedBody_add_savings w.middle f (i+1)
    (fun z hz => h _ (by simp [anchors,List.mem_map.mpr ⟨z,hz,rfl⟩]))
  simp only [seedWord,anchors,List.length_append,List.map_cons,List.map_map,
    Function.comp_def,indexedSum]
  rw [← h₂,← h₁]
  ac_rfl

theorem seedWord_literal_ends (w : Layout G) (f : ℕ → Bool) (i : ℕ) :
    ∃ u, w.seedWord f i = oldGap w.front++u++oldGap w.back :=
  ⟨w.first.word (f i)++seedBody f w.middle (i+1), by simp [seedWord,List.append_assoc]⟩

end Layout

namespace Mark

theorem shorter_same_residue {D T : ℕ} {p : Parse G X}
    (m : Mark G p) (short : ShortChoice G T) (hD : 0<D)
    (hcard : D≤m.selected.length)
    (hshort : ∀ s ∈ m.selected, s.2.after.yield.length<s.2.before.yield.length) :
    ∃ q : Parse G X, q.yield.length < p.yield.length ∧
      q.yield.length ≡ p.yield.length [MOD D] ∧
      ∃ v, q.yield = Layout.oldGap (m.compile short).layout.front ++ v ++
        Layout.oldGap (m.compile short).layout.back := by
  let plan := m.compile short
  let w := plan.layout
  have hanchors : w.anchors = m.selected := m.compile_selected short
  have hp : ∀ n ∈ w.anchors.map Slot.saving, 0<n := by
    intro n hn
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_pos_of_lt (hshort _ (hanchors ▸ hs))
  obtain ⟨i,j,_,_,hpos,hdiv⟩ := exists_balanced_saving (w.anchors.map Slot.saving) hD
    (by simpa only [List.length_map,hanchors] using hcard) hp
  let f := between i j
  let q := plan.replaySeeds f 0
  have he := w.seedWord_add_savings f 0 (fun s hs => (hshort s (hanchors ▸ hs)).le)
  have hnew : q.yield=w.seedWord f 0 := plan.replaySeeds_yield f 0
  have hold : p.yield=w.seedWord (fun _ => false) 0 := by
    rw [← plan.replaySeeds_yield,Plan.replaySeeds_all_old,m.compile_original]
  rw [← hnew,← hold] at he
  have hle : q.yield.length < p.yield.length := by
    change 0 < indexedSum f (w.anchors.map Slot.saving) 0 at hpos
    omega
  refine ⟨q,hle,(Nat.modEq_iff_dvd' hle.le).mpr ?_,?_⟩
  · rwa [show p.yield.length-q.yield.length=indexedSum f (w.anchors.map Slot.saving) 0 by omega]
  · rw [hnew]
    exact w.seedWord_literal_ends f 0

end Mark

end P11.FixedTyping.BinaryCFG
