import P13.OptimalBlockSelections
import P13.GreedyRecordCuts
import P13.OneHoleDecomposition

namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} [Semigroup T] {G : BinaryCFG N A} {X : N} {p : Parse G X}

namespace ShorteningTape
variable {n : ℕ} (q : ShorteningTape p n)

noncomputable def entries (t : PosWord A →ₙ* T) (i k : ℕ) :=
  (List.range' i k).map (q.entry t)

theorem entries_add (t : PosWord A →ₙ* T) (i j k : ℕ) :
    q.entries t i (j+k)=q.entries t i j++q.entries t (i+j) k := by
  rw [entries,entries,entries,←List.map_append,←List.range'_append_1]

theorem clean_entries (t : PosWord A →ₙ* T) (i k : ℕ) :
    PairSelect.clean (q.entries t i k)=(q.walk t i k).1 := by
  simp only [PairSelect.clean,entries,walk,List.map_map]
  induction (List.range' i k) with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons,List.prod_cons,Prod.mul_def,Function.comp_apply,ih]

theorem changed_entries (t : PosWord A →ₙ* T) (i k : ℕ) :
    ((q.entries t i k).map Prod.snd).prod=(q.walk t i k).2 := by
  simp only [entries,walk,List.map_map]
  induction (List.range' i k) with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons,List.prod_cons,Prod.mul_def,Function.comp_apply,ih]

theorem optimal_chain (t : PosWord A →ₙ* T)
    (optimal : ∀ i (h : i<n), (q.block i h).edit.Ordinary) (i k : ℕ) (h : i+k≤n) :
    ∃ v : ShortChain p (q.cut i) (q.cut (i+k)) k, v.Optimal ∧ v.colours t=q.entries t i k := by
  induction k generalizing i with
  | zero => exact ⟨.nil _,True.intro,rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,he⟩ := ih (i+1) (by omega)
    have hi : i<n := by omega
    rw [show i+(k+1)=i+1+k by omega]
    refine ⟨.cons (q.block i hi) v,⟨optimal i hi,hv⟩,?_⟩
    simp only [ShortChain.colours,he,entries,List.range'_succ,List.map_cons,entry,dif_pos hi]

theorem clean_factor (t : PosWord A →ₙ* T) {i j : ℕ} (hi : i≤j) (hj : j≤n) :
    PairSelect.clean (q.entries t i (j-i))=
      extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p (q.cut i) (q.cut j)).factor) := by
  rcases hi.lt_or_eq with h | rfl
  · obtain ⟨b,hb⟩ := q.block_for_interval t h hj
    exact (q.clean_entries t i (j-i)).trans (congrArg Prod.fst hb).symm
  · have hz : (ParseChange.unchanged p (q.cut i) (q.cut i)).factor=[] := by
      simp only [ParseChange.unchanged,ParseChange.factor,List.map_nil,renderEdits,List.drop_take_self]
    simp [hz,entries,PairSelect.clean]

end ShorteningTape

end P13.OneHole
