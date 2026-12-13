import P13.ExchangeIncidence
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic

/-! Recover actual middle-site indices from the fibres of the
outer-pair map. No arbitrary choice of middle indices is counted
twice: subtracting the fixed outer pair is injective. -/
namespace P13.OneHole
open Finset

variable {n : ℕ}

noncomputable def outer (t : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if h : t.Nonempty then {t.min' h,t.max' h} else ∅

theorem outer_triple {a b c : Fin n} (hab : a<b) (hbc : b<c) :
    outer ({a,b,c} : Finset (Fin n))={a,c} := by
  classical
  let t : Finset (Fin n) := {a,b,c}
  have ha : a∈t := by simp [t]
  have hc : c∈t := by simp [t]
  let ht : t.Nonempty := ⟨a,ha⟩
  have hmin : t.min' ht=a := by
    apply le_antisymm (min'_le _ _ ha)
    apply le_min'
    intro u hu
    simp only [t,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rfl
    · exact hab.le
    · exact (hab.trans hbc).le
  have hmax : t.max' ht=c := by
    apply le_antisymm ?_ (le_max' _ _ hc)
    apply max'_le
    intro u hu
    simp only [t,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (hab.trans hbc).le
    · exact hbc.le
    · rfl
  change outer t={a,c}
  simp only [outer,dif_pos ht,hmin,hmax]

theorem pair_eq_of_sorted {a b c d : Fin n} (hab : a<b) (hcd : c<d)
    (he : ({a,b} : Finset (Fin n))={c,d}) : a=c ∧ b=d := by
  have hc : a=c ∨ a=d := by
    have ha : a∈({a,b} : Finset (Fin n)) := by simp
    rw [he] at ha
    simpa only [mem_insert,mem_singleton] using ha
  have hb : b=c ∨ b=d := by
    have hb : b∈({a,b} : Finset (Fin n)) := by simp
    rw [he] at hb
    simpa only [mem_insert,mem_singleton] using hb
  rcases hc with h | h <;> rcases hb with h' | h' <;> omega

noncomputable def middle (hit : Fin n → Fin n → Fin n → Prop) (a c : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun b => a<b ∧ b<c ∧ hit a b c)

noncomputable def activeSites (hit : Fin n → Fin n → Fin n → Prop) : Finset (Finset (Fin n)) := by
  classical
  exact (univ.powersetCard 3).filter (fun t => ∃ a b c : Fin n, a<b ∧ b<c ∧ t={a,b,c} ∧ hit a b c)

theorem fibre_le_middle (hit : Fin n → Fin n → Fin n → Prop) {a c : Fin n} (hac : a<c) :
    ((activeSites hit).filter fun t => outer t={a,c}).card≤(middle hit a c).card := by
  classical
  let u : Finset (Fin n) := {a,c}
  let fibre := (activeSites hit).filter fun t => outer t=u
  let strip (t : Finset (Fin n)) := t\u
  have desc (t : Finset (Fin n)) (ht : t∈fibre) :
      ∃ b∈middle hit a c, t={a,b,c} := by
    obtain ⟨ht,ho⟩ := mem_filter.mp ht
    obtain ⟨i,j,k,hij,hjk,rfl,hHit⟩ := (mem_filter.mp ht).2
    rw [outer_triple hij hjk] at ho
    obtain ⟨rfl,rfl⟩ := pair_eq_of_sorted (hij.trans hjk) hac ho
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hij,hjk,hHit⟩,rfl⟩
  have hs : fibre.image strip ⊆ (middle hit a c).powersetCard 1 := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := desc p hp
    have hLt := (mem_filter.mp hb).2.1
    have hRt := (mem_filter.mp hb).2.2.1
    have he : strip ({a,b,c} : Finset (Fin n))={b} := by
      ext x
      simp only [strip,u,mem_sdiff,mem_insert,mem_singleton]
      omega
    rw [he]
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hb,card_singleton _⟩
  have hInj : Set.InjOn strip ↑fibre := by
    intro p hp q hq he
    obtain ⟨b,_,he₁⟩ := desc p hp
    obtain ⟨d,_,he₂⟩ := desc q hq
    have h1 : u⊆p := by rw [he₁]; simp [u,insert_subset_iff]
    have h2 : u⊆q := by rw [he₂]; simp [u,insert_subset_iff]
    change p\u=q\u at he
    rw [←sdiff_union_of_subset h1,←sdiff_union_of_subset h2,he]
  change fibre.card≤_
  rw [←card_image_of_injOn hInj]
  exact (card_le_card hs).trans_eq (by rw [card_powersetCard,Nat.choose_one_right])

/-- Combine the two incidence steps directly in indexed-site form. -/
theorem bound_from_middle (r B : ℕ) (hr : 3≤r) (hit : Fin n → Fin n → Fin n → Prop)
    (cover : ∀ F : Finset (Fin n), F.card=r → ∃ a∈F, ∃ b∈F, ∃ c∈F, a<b ∧ b<c ∧ hit a b c)
    (bound : ∀ a c, a<c → (middle hit a c).card≤B) :
    n≤r+3*r.choose 3*B := by
  classical
  apply bound_by_outer_fibres hr (activeSites hit) _ _ outer _ _
  · intro t ht
    exact (mem_powersetCard.mp (mem_filter.mp ht).1).2
  · intro F hF
    obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hHit⟩ := cover F hF
    have hcard : ({a,b,c} : Finset (Fin n)).card=3 :=
      card_eq_three.mpr ⟨a,b,c,hab.ne,(hab.trans hbc).ne,hbc.ne,rfl⟩
    exact ⟨{a,b,c},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩,
        a,b,c,hab,hbc,rfl,hHit⟩,by simp [insert_subset_iff,ha,hb,hc]⟩
  · intro t ht
    obtain ⟨a,b,c,hab,hbc,rfl,_⟩ := (mem_filter.mp ht).2
    rw [outer_triple hab hbc,card_pair (hab.trans hbc).ne]
  · intro u hu
    obtain ⟨a,c,hne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hu).2
    rcases lt_or_gt_of_ne hne with hac | hca
    · exact (fibre_le_middle hit hac).trans (bound a c hac)
    · rw [Finset.pair_comm a c]
      exact (fibre_le_middle hit hca).trans (bound c a hca)

end P13.OneHole
