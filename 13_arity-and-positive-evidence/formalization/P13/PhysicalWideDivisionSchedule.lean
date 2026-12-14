import P13.PhysicalDivisionSchedule

/-! Lift a serial division plan into an arbitrary bank, preserving
every column outside the selected layout. The quotient counts are
unchanged; only the physical width of each bank scan increases. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.Wide

def liftDivision {C E : ℕ} (layout : Fin C↪Fin E) (e : Fin 5↪Fin C) : Fin 5↪Fin E :=
  e.trans layout

theorem div_values_lift {C E : ℕ} (layout : Fin C↪Fin E) (e : Fin 5↪Fin C)
    (vals : Fin C→ℕ) (wide : Fin E→ℕ)
    (h : ∀ j,j≠e 2 → wide (layout j)=vals j) (j : Fin C) (hj : j≠e 2) :
    divValues (liftDivision layout e) wide (layout j)=divValues e vals j := by
  have h0 : e 0≠e 2 := fun he => (by decide : (0 : Fin 5)≠2) (e.injective he)
  have h1 : e 1≠e 2 := fun he => (by decide : (1 : Fin 5)≠2) (e.injective he)
  have h3 : e 3≠e 2 := fun he => (by decide : (3 : Fin 5)≠2) (e.injective he)
  simp only [divValues,liftDivision,Function.Embedding.trans_apply,Function.Embedding.apply_eq_iff_eq,
    h _ h0,h _ h1,h _ h3,h _ hj]

theorem div_values_outside {C E : ℕ} (layout : Fin C↪Fin E) (e : Fin 5↪Fin C)
    (wide : Fin E→ℕ) (j : Fin E) (hj : j∉Set.range layout) :
    divValues (liftDivision layout e) wide j=wide j := by
  have h1 : j≠layout (e 1) := fun hx => hj ⟨e 1,hx.symm⟩
  have h3 : j≠layout (e 3) := fun hx => hj ⟨e 3,hx.symm⟩
  simp [divValues,liftDivision,h1,h3]

theorem division_schedule_lift {C E width cost : ℕ} (layout : Fin C↪Fin E) (sc : Fin C)
    {steps : List (Fin 5↪Fin C)} {vals final : Fin C→ℕ}
    (h : ValidDivisionSchedule sc width steps vals final cost)
    (wide : Fin E→ℕ) (hRep : ∀ j,j≠sc → wide (layout j)=vals j) :
    ∃ out charge, ValidDivisionSchedule (layout sc) width (steps.map (liftDivision layout)) wide out charge ∧
       (∀ j,j≠sc → out (layout j)=final j) ∧
       (∀ j, j∉Set.range layout→ out j=wide j) ∧ charge≤cost*(4*(E*width)+3) := by
  induction h generalizing wide with
  | nil => exact ⟨wide,0,.nil,hRep,fun _ _ => rfl,by simp⟩
  | @cons e es vals final cost hScratch hRadix hOne hFit _ ih =>
    let f := liftDivision layout e
    have ha (j : Fin 5) (hj : j≠2) : wide (f j)=vals (e j) := hRep _ (by
      rw [←hScratch]; exact fun he => hj (e.injective he))
    have hLift : ∀ j,j≠sc → divValues f wide (layout j)=divValues e vals j := by
      rw [←hScratch] at hRep ⊢
      exact div_values_lift layout e vals wide hRep
    have h0 := ha 0 (by decide)
    have h1 := ha 1 (by decide)
    have h3 := ha 3 (by decide)
    have h4 := ha 4 (by decide)
    obtain ⟨out,charge,hSchedule,hRes,hOutside,hDebit⟩ :=
      ih (divValues f wide) hLift
    refine ⟨out,divCost f width wide+1+charge,
      .cons (show f 2=layout sc by change layout (e 2)=_; rw [hScratch])
        (by rw [h0]; exact hRadix) (h4.trans hOne) (by rw [h0,h1,h3]; exact hFit)
        hSchedule,hRes,?_,?_⟩
    · intro j hj
      exact (hOutside j hj).trans (div_values_outside _ _ _ _ hj)
    · have hFirst : divCost f width wide≤divCost e width vals*(4*(E*width)+3) := by
        simp only [divCost,h0,h1]
        rw [Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        have hK : 1≤4*(C*width)+3 := by omega
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (4*(E*width)+3) hK
      have hOne' : 1≤4*(E*width)+3 := by omega
      simp only [Nat.add_mul, Nat.one_mul]
      omega

end P13.Diagnostics.Indexed.PhysicalAdapter
