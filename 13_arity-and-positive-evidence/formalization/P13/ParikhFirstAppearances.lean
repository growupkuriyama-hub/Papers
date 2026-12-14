import P13.ParikhPumpWitness

/-! Only the order of first occurrences is needed for reachability
of pumps. After those insertions, every chosen pump may be replayed
arbitrarily many times. -/
namespace P13.Parikh
open P11.FixedTyping

variable {N A : Type*} {G : NullableBinaryCFG N A} [DecidableEq N] [Fintype N]

theorem History.monotone {S T : Finset N} {l : List (Pump G)} (h : History S l T) : S⊆T := by
  induction h with
  | nil => exact Finset.Subset.rfl
  | cons hL hRest ih => exact Finset.Subset.trans Finset.subset_union_left ih

theorem History.available {S T : Finset N} {l : List (Pump G)} (h : History S l T)
    {b : Pump G} (hb : b∈l) : b.label∈T := by
  induction h with
  | nil => simp at hb
  | @cons S T a rest hA hTail ih =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hTail.monotone (Finset.mem_union_left _ hA)
    · exact ih hb

theorem History.extend {S T : Finset N} {l r : List (Pump G)} (h : History S l T)
    (hR : ∀ a∈r,∃ b∈l,a=b) :
    ∃ U, History T r U := by
  induction r generalizing T l with
  | nil => exact ⟨T,.nil T⟩
  | cons b r ih =>
    obtain ⟨a,ha,rfl⟩ := hR b List.mem_cons_self
    have hA := h.available ha
    have hS := h.snoc b hA
    obtain ⟨U,hU⟩ := ih hS (fun a ha => by
      obtain ⟨v,hv,he⟩ := hR a (List.mem_cons_of_mem _ ha)
      exact ⟨v,List.mem_append_left _ hv,he⟩)
    exact ⟨U,.cons hA hU⟩

section
variable [DecidableEq (Pump G)]

theorem History.remove_known {S T : Finset N} {l : List (Pump G)} (h : History S l T)
    (b : Pump G) (already : b.labels ⊆ S) :
    History S (l.filter (fun a => decide (a≠b))) T := by
  induction h with
  | nil => exact .nil _
  | @cons S T a rest hA hR ih =>
    have hGrow : b.labels ⊆ S∪a.labels := already.trans Finset.subset_union_left
    by_cases he : a=b
    · subst a
      have hh := ih hGrow
      rw [Finset.union_eq_left.mpr already] at hh
      simpa using hh
    · simpa [he] using (History.cons hA (ih hGrow))

theorem History.firstAppearances {S T : Finset N} {l : List (Pump G)} (h : History S l T) :
    ∃ r : List (Pump G), History S r T ∧ r.Nodup ∧ (∀ p,p∈r ↔ p∈l) := by
  induction h with
  | nil => exact ⟨[],.nil _,List.nodup_nil,fun _ => Iff.rfl⟩
  | @cons S T b l hB hL ih =>
    obtain ⟨r,hR,hN,hEq⟩ := ih
    refine ⟨b::r.filter (fun a => decide (a≠b)),
      .cons hB (hR.remove_known b Finset.subset_union_right),
      List.nodup_cons.mpr ⟨?_,hN.filter _⟩,?_⟩
    · simp
    · intro a
      simp only [List.mem_cons,List.mem_filter,decide_eq_true_eq,hEq]
      tauto

end
end P13.Parikh
