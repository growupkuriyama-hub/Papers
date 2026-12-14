import P13.ExchangeFibre
import Mathlib.Data.Fintype.Prod

/-! The Stage-5 exchange proof chooses an actual endpoint pair by
averaging. The lower bound is integer and cross-multiplied; no
division or rounding is hidden in the chosen number of middles. -/
namespace P13.OneHole.Stage5
open Finset P13.OneHole

theorem endpoint_average {n r : ℕ} (hr : 3≤r) (hn : r≤n)
    (hit : Fin n→Fin n→Fin n→Prop)
    (cover : ∀ F : Finset (Fin n), F.card=r →
      ∃ a∈F, ∃ b∈F, ∃ c∈F, a<b ∧ b<c ∧ hit a b c) :
    ∃ a c : Fin n, a<c ∧ n-2≤3*r.choose 3*(middle hit a c).card := by
  classical
  let pairs : Finset (Fin n×Fin n) := univ.filter fun t => t.1<t.2
  let count (p : Fin n×Fin n) := (middle hit p.1 p.2).card
  have hne : pairs.Nonempty := by
    let x : Fin n := ⟨0,by omega⟩
    let y : Fin n := ⟨1,by omega⟩
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,show x<y from Nat.zero_lt_one⟩⟩
  obtain ⟨⟨a,c⟩,hac,hMax⟩ := exists_max_image pairs count hne
  have hAC : a<c := (mem_filter.mp hac).2
  let active := activeSites hit
  have hSize (t : Finset (Fin n)) (ht : t∈active) : t.card=3 :=
    (mem_powersetCard.mp (mem_filter.mp ht).1).2
  have hCover (F : Finset (Fin n)) (hF : F.card=r) : ∃ t∈active,t⊆F := by
    obtain ⟨i,hi,j,hj,k,hk,hij,hjk,hT⟩ := cover F hF
    have hcard : ({i,j,k} : Finset (Fin n)).card=3 :=
      card_eq_three.mpr ⟨i,j,k,hij.ne,(hij.trans hjk).ne,hjk.ne,rfl⟩
    exact ⟨{i,j,k},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩,
      i,j,k,hij,hjk,rfl,hT⟩,by simp [insert_subset_iff,hi,hj,hk]⟩
  have hMap (t : Finset (Fin n)) (ht : t∈active) : outer t ∈ (univ : Finset (Fin n)).powersetCard 2 := by
    obtain ⟨i,j,k,hij,hjk,rfl,_⟩ := (mem_filter.mp ht).2
    apply mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rw [outer_triple hij hjk,card_pair (hij.trans hjk).ne]
  have hPair (u : Finset (Fin n)) (hu : u∈(univ : Finset (Fin n)).powersetCard 2) :
      (active.filter fun t => outer t=u).card≤count (a,c) := by
    obtain ⟨i,k,he,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hu).2
    rcases lt_or_gt_of_ne he with hik|hki
    · exact (fibre_le_middle hit hik).trans (hMax (i,k) (mem_filter.mpr ⟨mem_univ _,hik⟩))
    · rw [Finset.pair_comm i k]
      exact (fibre_le_middle hit hki).trans (hMax (k,i) (mem_filter.mpr ⟨mem_univ _,hki⟩))
  have hu := card_le_mul_card_image_of_maps_to hMap (count (a,c)) hPair
  rw [card_powersetCard,card_univ,Fintype.card_fin] at hu
  have ha := (active_triple_count hr hn active hSize hCover).trans (Nat.mul_le_mul_right (r.choose 3) hu)
  have hmul := Nat.mul_le_mul_right 3 ha
  have he := Nat.choose_mul (n:=n) (k:=3) (s:=2) (by omega) (by decide)
  rw [show (3 : ℕ).choose 2=3 by decide,Nat.choose_one_right] at he
  rw [he] at hmul
  have hb : n.choose 2*(n-2)≤n.choose 2*(3*r.choose 3*count (a,c)) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hmul
  exact ⟨a,c,hAC,Nat.le_of_mul_le_mul_left hb (Nat.choose_pos (by omega : 2≤n))⟩

end P13.OneHole.Stage5
