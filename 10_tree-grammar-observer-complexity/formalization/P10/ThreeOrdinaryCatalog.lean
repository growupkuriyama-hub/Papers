import P10.ThreeOverall
import P10.RepeatedTermMatrices

namespace P10.ThreeLower

def OrdinarySimpleChain (m : A → A → A) : Prop :=
  OrdinaryCentral m Eq (fun _ _ => True) ∨
  ∃ e : ObserverCongruence (namedBinaryObserver m),
    OrdinaryCentral m Eq e.eqv.r ∧ OrdinaryCentral m e.eqv.r (fun _ _ => True)

theorem CentralRow.ordinary (r : CentralRow) (h : r.accepts=true) :
    OrdinarySimpleChain (table r.code) := by
  simp only [CentralRow.accepts,Bool.and_eq_true] at h
  by_cases ht : r.part=0
  · have hc : checkCentral (table r.code) eqFlag (fun _ _ => true) r.outer=true := by
      simpa [ht] using h.2
    exact Or.inl (by simpa [eqFlag,beq_iff_eq] using
      (getCentral _ eqFlag (fun _ _ => true) _ hc).ordinaryCentral)
  · have hh := h.2
    simp only [if_neg ht,Bool.and_eq_true] at hh
    refine Or.inr ⟨blockCongruence (table r.code) r.part hh.1.1,?_,?_⟩
    · simpa [eqFlag,beq_iff_eq] using (getCentral _ eqFlag (blockFlag r.part) _ hh.1.2).ordinaryCentral
    · simpa using (getCentral _ (blockFlag r.part) (fun _ _ => true) _ hh.2).ordinaryCentral

theorem centralCatalog_ordinary (n : Nat) (h : n ∈ centralCodes) :
    OrdinarySimpleChain (table n) := by
  obtain ⟨b,_,hn⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  exact r.ordinary (List.all_eq_true.mp b.checked r hr)

end P10.ThreeLower
