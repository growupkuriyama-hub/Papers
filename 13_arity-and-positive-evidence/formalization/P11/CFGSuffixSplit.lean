import P11.CFGSliceThickness

/-! The width-one instance deletes a fixed literal right suffix at
every raw label, including labels that are not initial. The outer
width bound E still controls the suffix length and the thickness. -/

namespace P11.FixedTyping.AlignedBlocks

open LetterTransducer
variable {N A : Type*}

def singletonBlocks (u : List A) : List (Block A 1) :=
  u.map (fun a => ⟨[a],rfl⟩)

@[simp] theorem expand_singletonBlocks (u : List A) : expand (singletonBlocks u)=u := by
  induction u <;> simp_all [singletonBlocks]

def suffixCell (X : N) (r : List A) :
    LetterTransducer.Cell N (State 1 [] r) :=
  (X,⟨start [],start_live 1 [] r (by decide)⟩,⟨stop r,stop_live 1 [] r (by decide)⟩)

theorem suffix_cell_iff (G : BinaryCFG N A) (X : N) (u r : List A) :
    (∃ q : (sliceGrammar G 1 [] r).Parse (suffixCell X r), q.yield=singletonBlocks u) ↔
      u≠[] ∧ ∃ p : G.Parse X, p.yield=u++r := by
  have hn : singletonBlocks u ≠ [] ↔ u ≠ [] := by simp [singletonBlocks]
  change (∃ q : (Product.grammar G (transducer 1 [] r)).Parse _, q.yield=_) ↔ _
  rw [Product.nonempty_output_iff,hn]
  constructor
  · rintro ⟨hu,p,hr⟩
    have he := (accepting_iff (by decide : 0<1) _ _).mp (forget_run hr)
    exact ⟨hu,p,by simpa using he⟩
  · rintro ⟨hu,p,hp⟩
    have hr := (accepting_iff (pre:=[]) (tail:=r) (by decide : 0<1) _ (singletonBlocks u)).mpr
      (by simpa using hp)
    obtain ⟨_,ht⟩ := restore_run (by decide : 0<1) hr (start_live 1 [] r (by decide))
    exact ⟨hu,p,ht⟩

/-- Suffix options themselves have the same ordinary-thickness
guarantee; they do not require short words in a prescribed fibre. -/
theorem suffix_hasShort [Fintype N] [Finite A] (G : BinaryCFG N A)
    {E T : ℕ} (r : List A) (hr : r.length < E) (hT : 1 ≤ T) (short : BinaryCFG.ShortChoice G T) :
    BinaryCFG.HasShort (sliceGrammar G 1 [] r) (sliceBound 1 E (Fintype.card N) T) :=
  slice_hasShort G (by decide) (by omega) (by simpa using (show 0 < E by omega)) hr hT short

end P11.FixedTyping.AlignedBlocks
