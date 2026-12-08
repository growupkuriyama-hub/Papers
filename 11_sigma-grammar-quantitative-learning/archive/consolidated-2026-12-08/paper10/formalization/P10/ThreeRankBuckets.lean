import P10.ThreeLayerCheck

namespace P10.ThreeLower

def rankDecode (code : Nat) (x : A) : Nat := (code / 3^x.val) % 3

theorem rankDecode_bound (code : Nat) (x : A) : rankDecode code x≤2 := by
  have h := Nat.mod_lt (code / 3^x.val) (by decide : 0<3)
  unfold rankDecode
  omega

def strictAccepts (row : Nat) : Bool :=
  decide (tableCode row<19683) && checkStrictRank (table (tableCode row)) (rankDecode (row/32768))

theorem strictAccepts_sound (row : Nat) (h : strictAccepts row=true) :
    ∃ ρ : A → Nat, (∀ x, ρ x≤2) ∧ CostRanking (namedBinaryObserver (table (tableCode row))) ρ := by
  simp only [strictAccepts,Bool.and_eq_true] at h
  exact ⟨_,rankDecode_bound _,checkStrictRank_sound _ _ h.2⟩

structure LayerRow where
  code : Nat
  rankCode : Nat
  cap0 : Nat
  cap1 : Nat
  cap2 : Nat

def LayerRow.accepts (row : LayerRow) : Bool :=
  let f := table row.code
  let ρ := rankDecode row.rankCode
  decide (row.code<19683) && checkAdmissible f ρ &&
  checkLayerCap f ρ 0 row.cap0 && checkLayerCap f ρ 1 row.cap1 && checkLayerCap f ρ 2 row.cap2

theorem LinearContext.RankTrace.rootRank {S : Signature.{0}} {B H : Type}
    {a : Algebra S B} {ρ : B → Nat} {k : Nat} {c : LinearContext S H} {p : H → B}
    (h : c.RankTrace a ρ k p) (hn : Nonempty H) : ρ (c.value a p)=k := by
  cases c with
  | ground => exact hn.elim PEmpty.elim
  | hole => exact h
  | fork => exact (h.2 hn).1

theorem LayerRow.sound (row : LayerRow) (h : row.accepts=true) :
    let a := namedBinaryObserver (table row.code)
    ∃ ρ : A → Nat, (∀ p, ρ p≤2) ∧ RankAdmissible a ρ ∧
      ∀ k, LayerCancellationBound a ρ k 4 := by
  simp only [LayerRow.accepts,Bool.and_eq_true] at h
  refine ⟨_,rankDecode_bound _,checkAdmissible_sound _ _ h.1.1.1.2,?_⟩
  intro k
  by_cases h0 : k=0
  · subst k
    exact checkLayerCap_sound _ _ _ _ h.1.1.2
  by_cases h1 : k=1
  · subst k
    exact checkLayerCap_sound _ _ _ _ h.1.2
  by_cases h2 : k=2
  · subst k
    exact checkLayerCap_sound _ _ _ _ h.2
  intro H hH hD c p p' ht _ _ hcard _
  have hpos : 0<Fintype.card H := by omega
  have hk := LinearContext.RankTrace.rootRank ht (Fintype.card_pos_iff.mp hpos)
  have hh := rankDecode_bound row.rankCode (c.value (namedBinaryObserver (table row.code)) p)
  omega

end P10.ThreeLower
