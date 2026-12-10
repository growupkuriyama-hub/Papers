import KuriyamaMathlib.Distribution.Calculus

/-! Fresh identity versus nonempty-word observation. Strong frame
identities survive deletion of epsilon after intersecting the
closure with the nonempty fibre. Weak identities require a
separate frame-stability proof. -/
namespace KuriyamaMathlib
universe u
variable {α : Type u}

def nonemptyWords (α : Type u) : Set (Word α) := {w | w≠[]}

def nonemptyPart (K : Set (Word α)) : Set (Word α) :=
  K ∩ nonemptyWords α

theorem strong_frame_nonemptyPart (L K : Set (Word α)) (C : Set (Context α))
    (h : exemplars L C=K) :
    closure L (nonemptyPart K) ∩ nonemptyWords α =
      exemplars L C ∩ nonemptyWords α := by
  apply Set.Subset.antisymm
  · rintro w ⟨hw,hn⟩
    refine ⟨?_,hn⟩
    intro c hc
    apply hw c
    intro x hx
    have hx' : x∈exemplars L C := h.symm ▸ hx.1
    exact hx' c hc
  · rintro w ⟨hw,hn⟩
    have hk : w∈K := h ▸ hw
    exact ⟨subset_closure L (nonemptyPart K) ⟨hk,hn⟩,hn⟩

theorem weak_frame_nonemptyPart (L K : Set (Word α)) (C : Set (Context α))
    (h : closure L K=exemplars L C)
    (hf : frames L (nonemptyPart K)=frames L K) :
    closure L (nonemptyPart K) ∩ nonemptyWords α =
      exemplars L C ∩ nonemptyWords α := by
  have he : closure L (nonemptyPart K)=closure L K := by
    unfold closure
    rw [hf]
  rw [he,h]

theorem frames_nonemptyPart_of_epsilon (L K : Set (Word α))
    (h : ∀ c∈frames L (nonemptyPart K), c.1++c.2∈L) :
    frames L (nonemptyPart K)=frames L K := by
  apply Set.Subset.antisymm
  · intro c hc w hw
    by_cases he : w=[]
    · subst w
      simpa using h c hc
    · exact hc w ⟨hw,he⟩
  · exact frames_antitone L (fun _ hw => hw.1)

theorem nonemptyPart_eq_of_not_nullable (K : Set (Word α)) (h : []∉K) :
    nonemptyPart K=K := by
  ext w
  constructor
  · exact fun hw => hw.1
  · intro hw
    refine ⟨hw,?_⟩
    intro he
    exact h (he ▸ hw)

end KuriyamaMathlib
