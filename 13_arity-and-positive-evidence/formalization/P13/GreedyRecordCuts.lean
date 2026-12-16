import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-! Partition a row of blocks by the last return to its present cut
record. Each new starting record disappears from the remaining suffix.
A zero-length return contributes no block. -/
namespace P13.OneHole

/-- One return interval, followed by at most one unmerged block, per
starting record. The stop index is the last cut, not the last block. -/
inductive RecordCuts {Q : Type*} (record : ℕ → Q) : ℕ → ℕ → ℕ → Type _
  | done (i : ℕ) : RecordCuts record i i 0
  | finish {i n : ℕ} : i<n → record i=record n → RecordCuts record i n 1
  | next {i j n k : ℕ} : i≤j → j<n → record i=record j →
      RecordCuts record (j+1) n k → RecordCuts record i n (k+1)

theorem greedy_record_cuts {Q : Type*} [Fintype Q] (record : ℕ → Q) {i n : ℕ}
    (h : i≤n) : ∃ k≤Fintype.card Q, Nonempty (RecordCuts record i n k) := by
  classical
  have go (pool : Finset Q) : ∀ {i n : ℕ}, i≤n →
      (∀ j, i≤j → j≤n → record j∈pool) →
      ∃ k≤pool.card, Nonempty (RecordCuts record i n k) := by
    induction pool using Finset.strongInduction with
    | H pool ih =>
      intro i n hin available
      by_cases hi : i=n
      · subst n
        exact ⟨0,Nat.zero_le _,⟨.done i⟩⟩
      let cand := (Finset.range (n+1)).filter fun j => i≤j ∧ record i=record j
      have self : i∈cand := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),le_rfl,rfl⟩
      let j := cand.max' ⟨i,self⟩
      have hj := Finset.mem_filter.mp (Finset.max'_mem cand ⟨i,self⟩)
      have hij := hj.2.1
      have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj.1)
      have hmem := available i le_rfl hin
      by_cases last : j=n
      · exact ⟨1,Finset.card_pos.mpr ⟨_,hmem⟩,
          ⟨.finish (lt_of_le_of_ne hin hi) (last ▸ hj.2.2)⟩⟩
      have hjlt := lt_of_le_of_ne hjn last
      have hpool : pool.erase (record i) ⊂ pool := Finset.erase_ssubset hmem
      have rest (k : ℕ) (hk : j+1≤k) (hkn : k≤n) : record k∈pool.erase (record i) := by
        have hik : i≤k := hij.trans (Nat.le_of_succ_le hk)
        refine Finset.mem_erase.mpr ⟨?_,available k hik hkn⟩
        intro eq
        have hh : k∈cand := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hik,eq.symm⟩
        have := Finset.le_max' cand _ hh
        omega
      obtain ⟨k,hk,⟨v⟩⟩ := ih _ hpool hjlt rest
      have hc := Finset.card_lt_card hpool
      exact ⟨k+1,by omega,⟨.next hij hjlt hj.2.2 v⟩⟩
  simpa using go Finset.univ h (fun _ _ _ => Finset.mem_univ _)

end P13.OneHole
