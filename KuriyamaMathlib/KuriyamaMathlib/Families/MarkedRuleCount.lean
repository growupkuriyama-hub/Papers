import KuriyamaMathlib.Families.MarkedCFG

/-! Explicit finite production enumeration for H_(k+1).
One clean rule and one unary rule with a clean child per index;
four additional rules for each positive child height.
The enumeration is injective and exhausts the relational rule set. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

inductive ExtraMarkRule where
  | unaryMarked | binaryLeft | binaryRight | binaryBoth
  deriving DecidableEq, Fintype

abbrev MarkProduction (n : Nat) :=
  MarkNT n × List (MixedSymbol (MarkNT n) Letter)

abbrev MarkRuleCode (k : Nat) :=
  Fin (k+1) ⊕ (Fin (k+1) ⊕ (Fin k × ExtraMarkRule))

def cleanProduction (k : Nat) (j : Fin (k+1)) : MarkProduction (k+1) :=
  ((j,false), if h : j.val = 0 then [Sum.inr Letter.leaf]
    else [Sum.inr binaryOpen, Sum.inl ((⟨j.val-1,by have hj := j.isLt; omega⟩ :
      Fin (k+1)),false), Sum.inl ((⟨j.val-1,by have hj := j.isLt; omega⟩ :
      Fin (k+1)),false), Sum.inr binaryClose])

def basicUnaryProduction (k : Nat) (j : Fin (k+1)) : MarkProduction (k+1) :=
  ((j,true), [Sum.inr unaryOpen, Sum.inl (j,false), Sum.inr unaryClose])

def extraProduction (k : Nat) (j : Fin k) (c : ExtraMarkRule) :
    MarkProduction (k+1) :=
  ((j.succ,true), match c with
    | .unaryMarked => [Sum.inr unaryOpen, Sum.inl (j.castSucc,true), Sum.inr unaryClose]
    | .binaryLeft => [Sum.inr binaryOpen, Sum.inl (j.castSucc,true),
        Sum.inl (j.succ,false), Sum.inr binaryClose]
    | .binaryRight => [Sum.inr binaryOpen, Sum.inl (j.succ,false),
        Sum.inl (j.castSucc,true), Sum.inr binaryClose]
    | .binaryBoth => [Sum.inr binaryOpen, Sum.inl (j.castSucc,true),
        Sum.inl (j.castSucc,true), Sum.inr binaryClose])

def decodeMarkRule (k : Nat) : MarkRuleCode k → MarkProduction (k+1)
  | .inl j => cleanProduction k j
  | .inr (.inl j) => basicUnaryProduction k j
  | .inr (.inr (j,c)) => extraProduction k j c

theorem decodeMarkRule_sound (k : Nat) (c : MarkRuleCode k) :
    markRules (k+1) (decodeMarkRule k c).1 (decodeMarkRule k c).2 := by
  rcases c with j | (j | ⟨j,c⟩)
  · by_cases h : j.val = 0
    · exact Or.inl (by simpa [decodeMarkRule,cleanProduction,markLevel,h])
    · let B : MarkNT (k+1) := (⟨j.val-1,by have hj := j.isLt; omega⟩,false)
      apply Or.inr
      apply Or.inr
      refine ⟨B,B,?_,?_,?_,?_⟩
      all_goals simp [decodeMarkRule,cleanProduction,markLevel,B,h] <;> omega
  · exact Or.inr (Or.inl ⟨(j,false),by simp [decodeMarkRule,basicUnaryProduction,markLevel],
      rfl,rfl⟩)
  · cases c with
    | unaryMarked =>
      exact Or.inr (Or.inl ⟨(j.castSucc,true),
        by simp [decodeMarkRule,extraProduction,markLevel] <;> omega,rfl,rfl⟩)
    | binaryLeft =>
      exact Or.inr (Or.inr ⟨(j.castSucc,true),(j.succ,false),
        by simp [decodeMarkRule,extraProduction,markLevel] <;> omega,
        by simp [decodeMarkRule,extraProduction,markLevel],rfl,rfl⟩)
    | binaryRight =>
      exact Or.inr (Or.inr ⟨(j.succ,false),(j.castSucc,true),
        by simp [decodeMarkRule,extraProduction,markLevel],
        by simp [decodeMarkRule,extraProduction,markLevel] <;> omega,rfl,rfl⟩)
    | binaryBoth =>
      exact Or.inr (Or.inr ⟨(j.castSucc,true),(j.castSucc,true),
        by simp [decodeMarkRule,extraProduction,markLevel] <;> omega,
        by simp [decodeMarkRule,extraProduction,markLevel] <;> omega,rfl,rfl⟩)

theorem decodeMarkRule_injective (k : Nat) : Function.Injective (decodeMarkRule k) := by
  intro c d h
  rcases c with i | (i | ⟨i,c⟩) <;> rcases d with j | (j | ⟨j,d⟩)
  · have he : i = j := congrArg (fun p => p.1.1) h
    subst j
    rfl
  · have he : false = true := congrArg (fun p => p.1.2) h
    cases he
  · have he : false = true := congrArg (fun p => p.1.2) h
    cases he
  · have he : true = false := congrArg (fun p => p.1.2) h
    cases he
  · have he : i = j := congrArg (fun p => p.1.1) h
    subst j
    rfl
  · cases d <;> simp [decodeMarkRule,basicUnaryProduction,extraProduction] at h
  · have he : true = false := congrArg (fun p => p.1.2) h
    cases he
  · cases c <;> simp [decodeMarkRule,basicUnaryProduction,extraProduction] at h
  · have he : i.val+1 = j.val+1 := congrArg (fun p => p.1.1.val) h
    have hij : i = j := Fin.ext (by omega)
    subst j
    cases c <;> cases d <;> simp_all [decodeMarkRule,extraProduction]

def markProductions (k : Nat) : Finset (MarkProduction (k+1)) :=
  Finset.univ.map ⟨decodeMarkRule k,decodeMarkRule_injective k⟩

theorem markProductions_card (k : Nat) :
    (markProductions k).card = 6*(k+1)-4 := by
  have hExtra : Fintype.card ExtraMarkRule = 4 := by decide
  rw [markProductions,Finset.card_map,Finset.card_univ]
  simp only [MarkRuleCode,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hExtra]
  omega

theorem markProductions_sound (k : Nat) (p : MarkProduction (k+1))
    (hp : p ∈ markProductions k) : markRules (k+1) p.1 p.2 := by
  obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hp
  exact decodeMarkRule_sound k c

/-- Labels at each level and mark are unique. -/
theorem markNT_eq_of_level {n : Nat} {A B : MarkNT n}
    (hl : markLevel A = markLevel B) (hb : A.2 = B.2) : A = B := by
  apply Prod.ext
  · apply Fin.ext
    unfold markLevel at hl
    rw [hb] at hl
    omega
  · exact hb

theorem decodeMarkRule_complete (k : Nat) (A : MarkNT (k+1))
    (rhs : List (MixedSymbol (MarkNT (k+1)) Letter)) (h : markRules (k+1) A rhs) :
    ∃ c : MarkRuleCode k, decodeMarkRule k c = (A,rhs) := by
  rcases h with ⟨hl,hb,rfl⟩ | ⟨B,hl,hb,rfl⟩ | ⟨B,C,hl,hl',hb,rfl⟩
  · have ha : A.1.val = 0 := by simpa [markLevel,hb] using hl
    refine ⟨Sum.inl A.1,?_⟩
    have hA : (A.1,false) = A := Prod.ext rfl hb.symm
    simp [decodeMarkRule,cleanProduction,ha,hA]
  · cases hc : B.2 with
    | false =>
      have hv : A.1.val = B.1.val := by simpa [markLevel,hb,hc] using hl
      have hA : (B.1,true) = A := Prod.ext (Fin.ext hv.symm) hb.symm
      have hB : (B.1,false) = B := Prod.ext rfl hc.symm
      refine ⟨Sum.inr (Sum.inl B.1),?_⟩
      simp only [decodeMarkRule,basicUnaryProduction,hA,hB]
    | true =>
      have hv : A.1.val = B.1.val+1 := by
        simp [markLevel,hb,hc] at hl <;> omega
      let j : Fin k := ⟨B.1.val,by have ha := A.1.isLt; omega⟩
      have hA : (j.succ,true) = A := Prod.ext (Fin.ext (by exact hv.symm)) hb.symm
      have hB : (j.castSucc,true) = B := Prod.ext (Fin.ext rfl) hc.symm
      refine ⟨Sum.inr (Sum.inr (j,.unaryMarked)),?_⟩
      simp only [decodeMarkRule,extraProduction,hA,hB]
  · cases hB : B.2 <;> cases hC : C.2
    · have hA : A.2 = false := by simpa [hB,hC] using hb
      have hv : A.1.val = B.1.val+1 := by simpa [markLevel,hA,hB] using hl
      have hv' : A.1.val = C.1.val+1 := by simpa [markLevel,hA,hC] using hl'
      have hn : A.1.val ≠ 0 := by omega
      have hAB : ((⟨A.1.val-1,by have ha := A.1.isLt; omega⟩ : Fin (k+1)),false) = B :=
        Prod.ext (Fin.ext (by change A.1.val-1 = B.1.val; omega)) hB.symm
      have hAC : B = C := markNT_eq_of_level (by omega) (hB.trans hC.symm)
      refine ⟨Sum.inl A.1,?_⟩
      have he : (A.1,false) = A := Prod.ext rfl hA.symm
      simp [decodeMarkRule,cleanProduction,hn,hAB,he,hAC]
    · have hA : A.2 = true := by simpa [hB,hC] using hb
      have hv : A.1.val = B.1.val := by
        simp [markLevel,hA,hB] at hl <;> omega
      have hv' : A.1.val = C.1.val+1 := by
        simp [markLevel,hA,hC] at hl' <;> omega
      let j : Fin k := ⟨C.1.val,by have ha := A.1.isLt; omega⟩
      have ha : (j.succ,true) = A := Prod.ext (Fin.ext hv'.symm) hA.symm
      have hb' : (j.succ,false) = B := Prod.ext (Fin.ext (by change C.1.val+1=B.1.val; omega)) hB.symm
      have hc' : (j.castSucc,true) = C := Prod.ext (Fin.ext rfl) hC.symm
      exact ⟨Sum.inr (Sum.inr (j,.binaryRight)),by simp only [decodeMarkRule,extraProduction,ha,hb',hc']⟩
    · have hA : A.2 = true := by simpa [hB,hC] using hb
      have hv : A.1.val = B.1.val+1 := by
        simp [markLevel,hA,hB] at hl <;> omega
      have hv' : A.1.val = C.1.val := by
        simp [markLevel,hA,hC] at hl' <;> omega
      let j : Fin k := ⟨B.1.val,by have ha := A.1.isLt; omega⟩
      have ha : (j.succ,true) = A := Prod.ext (Fin.ext hv.symm) hA.symm
      have hb' : (j.castSucc,true) = B := Prod.ext (Fin.ext rfl) hB.symm
      have hc' : (j.succ,false) = C := Prod.ext (Fin.ext (by change B.1.val+1=C.1.val; omega)) hC.symm
      exact ⟨Sum.inr (Sum.inr (j,.binaryLeft)),by simp only [decodeMarkRule,extraProduction,ha,hb',hc']⟩
    · have hA : A.2 = true := by simpa [hB,hC] using hb
      have hv : A.1.val = B.1.val+1 := by
        simp [markLevel,hA,hB] at hl <;> omega
      let j : Fin k := ⟨B.1.val,by have ha := A.1.isLt; omega⟩
      have ha : (j.succ,true) = A := Prod.ext (Fin.ext hv.symm) hA.symm
      have hb' : (j.castSucc,true) = B := Prod.ext (Fin.ext rfl) hB.symm
      have hc' : B = C := markNT_eq_of_level (by omega) (hB.trans hC.symm)
      exact ⟨Sum.inr (Sum.inr (j,.binaryBoth)),by simp only [decodeMarkRule,extraProduction,ha,hb',hc']⟩

theorem markProductions_iff (k : Nat) (A : MarkNT (k+1))
    (rhs : List (MixedSymbol (MarkNT (k+1)) Letter)) :
    (A,rhs) ∈ markProductions k ↔ markRules (k+1) A rhs := by
  constructor
  · exact markProductions_sound k (A,rhs)
  · intro h
    obtain ⟨c,hc⟩ := decodeMarkRule_complete k A rhs h
    exact Finset.mem_map.mpr ⟨c,Finset.mem_univ _,hc⟩

end KuriyamaMathlib.BracketedDoubling
