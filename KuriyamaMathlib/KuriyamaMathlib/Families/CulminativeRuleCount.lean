import KuriyamaMathlib.Families.CulminativeCFG

namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

abbrev OneMarkRuleCode (k : Nat) :=
  Fin (k+1) ⊕ (Fin (k+1) ⊕ (Fin k × Bool))

def oneMarkCodeEmbedding (k : Nat) : OneMarkRuleCode k → MarkRuleCode k
  | .inl j => .inl j
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr (j,b)) => .inr (.inr (j,if b then .binaryLeft else .binaryRight))

theorem oneMarkCodeEmbedding_injective (k : Nat) :
    Function.Injective (oneMarkCodeEmbedding k) := by
  intro c d h
  rcases c with i | (i | ⟨i,b⟩) <;> rcases d with j | (j | ⟨j,c⟩) <;>
    simp [oneMarkCodeEmbedding] at h ⊢
  · exact h
  · exact h
  · cases b <;> cases c <;> simp_all

def decodeOneMarkRule (k : Nat) (c : OneMarkRuleCode k) : MarkProduction (k+1) :=
  decodeMarkRule k (oneMarkCodeEmbedding k c)

theorem decodeOneMarkRule_injective (k : Nat) :
    Function.Injective (decodeOneMarkRule k) :=
  (decodeMarkRule_injective k).comp (oneMarkCodeEmbedding_injective k)

theorem decodeOneMarkRule_sound (k : Nat) (c : OneMarkRuleCode k) :
    oneMarkRules (k+1) (decodeOneMarkRule k c).1 (decodeOneMarkRule k c).2 := by
  rcases c with j | (j | ⟨j,b⟩)
  · by_cases h : j.val=0
    · exact Or.inl (by simpa [decodeOneMarkRule,oneMarkCodeEmbedding,decodeMarkRule,cleanProduction,markLevel,h])
    · let B : MarkNT (k+1) := (⟨j.val-1,by have hj := j.isLt; omega⟩,false)
      apply Or.inr
      apply Or.inr
      refine ⟨B,B,?_,?_,?_,?_⟩
      all_goals simp [decodeOneMarkRule,oneMarkCodeEmbedding,decodeMarkRule,cleanProduction,markLevel,markNumber,B,h] <;> omega
  · exact Or.inr (Or.inl ⟨(j,false),by simp [decodeOneMarkRule,oneMarkCodeEmbedding,decodeMarkRule,basicUnaryProduction,markLevel],rfl,rfl,rfl⟩)
  · cases b with
    | false =>
      exact Or.inr (Or.inr ⟨(j.succ,false),(j.castSucc,true),
        by simp [decodeOneMarkRule,oneMarkCodeEmbedding,decodeMarkRule,extraProduction,markLevel],
        by simp [decodeOneMarkRule,oneMarkCodeEmbedding,decodeMarkRule,extraProduction,markLevel] <;> omega,rfl,rfl⟩)
    | true =>
      exact Or.inr (Or.inr ⟨(j.castSucc,true),(j.succ,false),
        by simp [decodeOneMarkRule,oneMarkCodeEmbedding,decodeMarkRule,extraProduction,markLevel] <;> omega,
        by simp [decodeOneMarkRule,oneMarkCodeEmbedding,decodeMarkRule,extraProduction,markLevel],rfl,rfl⟩)

theorem oneMarkRules_subset (n : Nat) (A : MarkNT n)
    (rhs : List (MixedSymbol (MarkNT n) Letter)) (h : oneMarkRules n A rhs) :
    markRules n A rhs := by
  rcases h with h | ⟨B,hl,hb,_,rfl⟩ | ⟨B,C,hl,hl',hm,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨B,hl,hb,rfl⟩)
  · refine Or.inr (Or.inr ⟨B,C,hl,hl',?_,rfl⟩)
    cases ha : A.2 <;> cases hb : B.2 <;> cases hc : C.2 <;>
      simp [markNumber,ha,hb,hc] at hm ⊢

theorem decodeOneMarkRule_complete (k : Nat) (A : MarkNT (k+1))
    (rhs : List (MixedSymbol (MarkNT (k+1)) Letter)) (h : oneMarkRules (k+1) A rhs) :
    ∃ c : OneMarkRuleCode k, decodeOneMarkRule k c=(A,rhs) := by
  obtain ⟨c,hc⟩ := decodeMarkRule_complete k A rhs (oneMarkRules_subset _ _ _ h)
  have hh : oneMarkRules (k+1) (decodeMarkRule k c).1 (decodeMarkRule k c).2 := by
    rw [hc]
    exact h
  rcases c with j | (j | ⟨j,c⟩)
  · exact ⟨Sum.inl j,hc⟩
  · exact ⟨Sum.inr (Sum.inl j),hc⟩
  · cases c with
    | binaryLeft => exact ⟨Sum.inr (Sum.inr (j,true)),hc⟩
    | binaryRight => exact ⟨Sum.inr (Sum.inr (j,false)),hc⟩
    | unaryMarked =>
      simp [decodeMarkRule,extraProduction,oneMarkRules,markLevel,markNumber] at hh
    | binaryBoth =>
      simp [decodeMarkRule,extraProduction,oneMarkRules,markLevel,markNumber] at hh

def oneMarkProductions (k : Nat) : Finset (MarkProduction (k+1)) :=
  Finset.univ.map ⟨decodeOneMarkRule k,decodeOneMarkRule_injective k⟩

theorem oneMarkProductions_card (k : Nat) :
    (oneMarkProductions k).card=4*(k+1)-2 := by
  rw [oneMarkProductions,Finset.card_map,Finset.card_univ]
  simp only [OneMarkRuleCode,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem oneMarkProductions_iff (k : Nat) (A : MarkNT (k+1))
    (rhs : List (MixedSymbol (MarkNT (k+1)) Letter)) :
    (A,rhs)∈oneMarkProductions k ↔ oneMarkRules (k+1) A rhs := by
  constructor
  · intro h
    obtain ⟨c,_,hc⟩ := Finset.mem_map.mp h
    change decodeOneMarkRule k c = (A,rhs) at hc
    have hs := decodeOneMarkRule_sound k c
    rw [hc] at hs
    exact hs
  · intro h
    obtain ⟨c,hc⟩ := decodeOneMarkRule_complete k A rhs h
    exact Finset.mem_map.mpr ⟨c,Finset.mem_univ _,hc⟩

theorem oneMarkRules_rhs_attained (k : Nat) (hk : 1≤k) :
    ∃ A rhs, oneMarkRules (k+1) A rhs ∧ rhs.length=4 := by
  let j : Fin k := ⟨0,by omega⟩
  let c : OneMarkRuleCode k := Sum.inr (Sum.inr (j,true))
  exact ⟨(decodeOneMarkRule k c).1,(decodeOneMarkRule k c).2,
    decodeOneMarkRule_sound k c,rfl⟩

end KuriyamaMathlib.BracketedDoubling
