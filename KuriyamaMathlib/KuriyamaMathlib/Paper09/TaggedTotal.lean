import KuriyamaMathlib.Paper09.TaggedPresentation
import KuriyamaMathlib.Paper09.ExactPresentations
import KuriyamaMathlib.Families.MarkedRuleCount

/-! Paper 09 rem:Hn-total and thm:tagged (a), total length.

With one unit per production and per context on top of the lengths
(def:presentation), the productions of `H_n` have total length exactly
`28n-22`, and the strong 1-context presentation of `M♯_n` of
`TaggedPresentation` has total length exactly `2n²+42n-19` (`n = k+1`;
stated as `total + 19 = 2n² + 42n`). -/
namespace KuriyamaMathlib.TaggedDoubling
open LeanCfgProject.TCS1
open BracketedDoubling
open scoped BigOperators

/-! Sums over levels. -/

theorem fin_sum_two_mul_add (k c : Nat) :
    ∑ j : Fin (k + 1), (2 * (j : Nat) + c) = (k + 1) * k + c * (k + 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => i) (k + 1)]
  have h := Finset.sum_range_id_mul_two (k + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.mul_comm 2, h]
  ring

theorem sum_markLevel_add (k c : Nat) :
    ∑ A : MarkNT (k + 1), (markLevel A + c) = (k + 1) * k + (2 * c + 1) * (k + 1) := by
  calc
    ∑ A : MarkNT (k + 1), (markLevel A + c) = ∑ j : Fin (k + 1), (2 * (j : Nat) + (2 * c + 1)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      simp [Fintype.sum_bool, markLevel] <;> omega
    _ = _ := fin_sum_two_mul_add k (2 * c + 1)

/-! Remark 5.3 (rem:Hn-total): the productions of `H_n`. -/

def extraLen : ExtraMarkRule → Nat
  | .unaryMarked => 4
  | .binaryLeft => 5
  | .binaryRight => 5
  | .binaryBoth => 5

theorem extra_len (k : Nat) (j : Fin k) (c : ExtraMarkRule) :
    (extraProduction k j c).2.length + 1 = extraLen c := by
  cases c <;> rfl

theorem extraLen_sum : ∑ c : ExtraMarkRule, extraLen c = 19 := by decide

theorem clean_len_zero (k : Nat) : (cleanProduction k 0).2.length + 1 = 2 := by
  simp [cleanProduction]

theorem clean_len_succ (k : Nat) (i : Fin k) : (cleanProduction k i.succ).2.length + 1 = 5 := by
  simp [cleanProduction]

theorem basic_len (k : Nat) (j : Fin (k + 1)) : (basicUnaryProduction k j).2.length + 1 = 4 := rfl

/-- rem:Hn-total, production part: `28n-22` for `n = k+1`. -/
theorem markProductions_length (k : Nat) :
    productionLength (markProductions k) = 28 * k + 6 := by
  have h₁ : ∑ j : Fin (k + 1), ((cleanProduction k j).2.length + 1) = 5 * k + 2 := by
    rw [Fin.sum_univ_succ]
    simp only [clean_len_zero, clean_len_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  have h₂ : ∑ j : Fin (k + 1), ((basicUnaryProduction k j).2.length + 1) = 4 * (k + 1) := by
    simp only [basic_len, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₃ : ∑ j : Fin k, ∑ c : ExtraMarkRule, ((extraProduction k j c).2.length + 1) = 19 * k := by
    simp only [extra_len, extraLen_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  unfold productionLength markProductions
  rw [Finset.sum_map, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Function.Embedding.coeFn_mk, decodeMarkRule, h₁, h₂, h₃]
  omega

/-! The productions and contexts of the tagged presentation. -/

theorem liftSym_injective {n : Nat} : Function.Injective (liftSym (n := n)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [liftSym]

def liftProd (k : Nat) (p : MarkProduction (k + 1)) :
    Option (MarkNT (k + 1)) × List (MixedSymbol (Option (MarkNT (k + 1))) TLetter) :=
  (some p.1, p.2.map liftSym)

theorem liftProd_injective (k : Nat) : Function.Injective (liftProd k) := by
  intro p q h
  simp only [liftProd, Prod.mk.injEq, Option.some.injEq] at h
  exact Prod.ext h.1 ((List.map_inj_right (fun x y hxy => liftSym_injective hxy)).mp h.2)

def tagProd (k : Nat) (A : MarkNT (k + 1)) :
    Option (MarkNT (k + 1)) × List (MixedSymbol (Option (MarkNT (k + 1))) TLetter) :=
  (none, tagSyms (tagOf A) (markLevel A) ++ [.inl (some A)])

theorem tagProd_injective (k : Nat) : Function.Injective (tagProd k) := by
  intro A B h
  have h' := congrArg (fun p => p.2.getLast?) h
  simpa [tagProd] using h'

def topProd (k : Nat) :
    Option (MarkNT (k + 1)) × List (MixedSymbol (Option (MarkNT (k + 1))) TLetter) :=
  (none, [.inl (some (markedStart k))])

def tProductions (k : Nat) :
    Finset (Option (MarkNT (k + 1)) × List (MixedSymbol (Option (MarkNT (k + 1))) TLetter)) :=
  (markProductions k).map ⟨liftProd k, liftProd_injective k⟩ ∪
    insert (topProd k) (Finset.univ.map ⟨tagProd k, tagProd_injective k⟩)

/-- The finite set lists exactly the productions of the grammar. -/
theorem tProductions_iff (k : Nat) (B : Option (MarkNT (k + 1)))
    (rhs : List (MixedSymbol (Option (MarkNT (k + 1))) TLetter)) :
    (B, rhs) ∈ tProductions k ↔ TRules k B rhs := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p, hp, he⟩ := Finset.mem_map.mp h
      simp only [Function.Embedding.coeFn_mk, liftProd, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact TRules.lift p.1 p.2 (markProductions_sound k p hp)
    · rcases Finset.mem_insert.mp h with h | h
      · simp only [topProd, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact TRules.top
      · obtain ⟨A, -, he⟩ := Finset.mem_map.mp h
        simp only [Function.Embedding.coeFn_mk, tagProd, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact TRules.tagged A
  · intro h
    cases h with
    | lift A rhs hr =>
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨(A, rhs), (markProductions_iff k A rhs).mpr hr, rfl⟩)
    | top => exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    | tagged A =>
      exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨A, Finset.mem_univ _, rfl⟩))

theorem tProductions_length (k : Nat) :
    productionLength (tProductions k) = 28 * k + 6 + (2 + ((k + 1) * k + 9 * (k + 1))) := by
  have hdisj : Disjoint ((markProductions k).map ⟨liftProd k, liftProd_injective k⟩)
      (insert (topProd k) (Finset.univ.map ⟨tagProd k, tagProd_injective k⟩)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨p', -, rfl⟩ := Finset.mem_map.mp hp
    rcases Finset.mem_insert.mp hq with h | h
    · simp [liftProd, topProd] at h
    · obtain ⟨A, -, he⟩ := Finset.mem_map.mp h
      simp [liftProd, tagProd] at he
  have hnot : topProd k ∉ Finset.univ.map ⟨tagProd k, tagProd_injective k⟩ := by
    intro h
    obtain ⟨A, -, he⟩ := Finset.mem_map.mp h
    have hl := congrArg (fun p => p.2.length) he
    simp [tagProd, topProd, tagSyms, tagWord] at hl <;> omega
  unfold productionLength tProductions
  rw [Finset.sum_union hdisj, Finset.sum_insert hnot, Finset.sum_map, Finset.sum_map]
  have h₀ : (topProd k).2.length + 1 = 2 := rfl
  have h₁ : ∑ p ∈ markProductions k, ((liftProd k p).2.length + 1) = 28 * k + 6 := by
    rw [← markProductions_length k]
    unfold productionLength
    simp [liftProd]
  have h₂ : ∑ A : MarkNT (k + 1), ((tagProd k A).2.length + 1) =
      ∑ A : MarkNT (k + 1), (markLevel A + 4) := by
    apply Finset.sum_congr rfl
    intro A _
    simp [tagProd, tagSyms, tagWord] <;> omega
  simp only [Function.Embedding.coeFn_mk, h₀, h₁, h₂, sum_markLevel_add]
  ring

def tFrames (k : Nat) (B : Option (MarkNT (k + 1))) : Finset (Context TLetter) := {tctx k B}

theorem tFrames_length (k : Nat) :
    frameLength (tFrames k) = 1 + ((k + 1) * k + 7 * (k + 1)) := by
  unfold frameLength tFrames
  simp only [Finset.sum_singleton]
  rw [Fintype.sum_option]
  have h : ∑ A : MarkNT (k + 1), ((tctx k (some A)).1.length + (tctx k (some A)).2.length + 1) =
      ∑ A : MarkNT (k + 1), (markLevel A + 3) := by
    apply Finset.sum_congr rfl
    intro A _
    simp [tctx, tagWord] <;> omega
  have h0 : (tctx k none).1.length + (tctx k none).2.length + 1 = 1 := rfl
  rw [h0, h, sum_markLevel_add]
  ring

/-- Theorem 6.10(a), total length: `2n² + 42n - 19` for `n = k+1`
(stated without subtraction). -/
theorem tagged_total_length (k : Nat) :
    productionLength (tProductions k) + frameLength (tFrames k) + 19 =
      2 * (k + 1) ^ 2 + 42 * (k + 1) := by
  rw [tProductions_length, tFrames_length]
  ring

/-- Remark 5.3 in the paper's form: `28n - 22` for `n ≥ 1`. -/
theorem markProductions_length_paper (n : Nat) (hn : 1 ≤ n) :
    productionLength (markProductions (n - 1)) = 28 * n - 22 := by
  rw [markProductions_length]
  omega

end KuriyamaMathlib.TaggedDoubling
