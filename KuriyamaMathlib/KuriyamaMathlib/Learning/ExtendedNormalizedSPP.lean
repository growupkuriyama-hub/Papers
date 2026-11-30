import KuriyamaMathlib.Learning.ExtendedNormalizedAtoms

/-! Combine the two length-lex normalization cases with the
eight-operation SPP and a single short positive datum.
Minimality is global, not merely relative to contexts of the datum. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter
open ExtendedExpr

def normalizedFrame (binaryFirst : Bool) (n i : Nat) : Context Letter :=
  if binaryFirst then shortBinaryFrame i (n-i) else unaryFrame (n-i)

def normalizedMarkedExpr (binaryFirst : Bool) {n : Nat} (A : MarkNT n) :
    ExtendedExpr Letter :=
  if A.2 then .inter (.atom (normalizedFrame binaryFirst n (markLevel A))) hasUnaryExpr
  else .atom (normalizedFrame binaryFirst n (markLevel A))

def globallyMinimalAtom (L : Set (Word Letter)) (lt : Letter → Letter → Prop)
    (c : Context Letter) : Prop :=
  ∀ d, contextQuotient L d=contextQuotient L c → ¬ atomPairOrder lt d c

theorem emptyFrame_min (lt : Letter → Letter → Prop) (c : Context Letter) :
    ¬ atomPairOrder lt c ([],[]) := by
  intro h
  rcases h with h | ⟨hp,h⟩
  · rcases h with h | ⟨he,h⟩
    · simp at h
    · have hp : c.1=[] := List.length_eq_zero_iff.mp he
      simp [hp,atomLex] at h
  · rcases h with h | ⟨he,h⟩
    · simp at h
    · have hq : c.2=[] := List.length_eq_zero_iff.mp he
      simp [hq,atomLex] at h

theorem normalizedFrame_quotient (binaryFirst : Bool) (n i : Nat)
    (hn : 2 ≤ n) (hi : i ≤ n) :
    contextQuotient (deletedLanguage n) (normalizedFrame binaryFirst n i)=
      if i=n then deletedLanguage n else fullLanguage i := by
  by_cases he : i=n
  · subst i
    cases binaryFirst <;>
      simp only [normalizedFrame,Bool.false_eq_true,if_false,if_true,Nat.sub_self,
        shortBinaryFrame,unaryFrame] <;>
      change exemplars (deletedLanguage n) {unaryFrame 0}=deletedLanguage n <;>
      exact deletedLanguage_root_frame n
  · let d := n-i-1
    have hd : n-i=d+1 := by dsimp [d]; omega
    have hs : i+d+1=n := by dsimp [d]; omega
    cases binaryFirst with
    | false =>
      have hf := deletedLanguage_inner_frame i d
      rw [show i+(d+1)=n by omega] at hf
      simpa [normalizedFrame,he,hd,contextQuotient] using hf
    | true =>
      have hf := shortBinaryFrame_quotient i d (by omega)
      rw [hs] at hf
      simpa [normalizedFrame,he,hd] using hf

theorem normalizedFrame_min (binaryFirst : Bool) (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (horder : if binaryFirst then ¬ lt unaryOpen binaryOpen else ¬ lt binaryOpen unaryOpen)
    (n i : Nat) (hn : 2 ≤ n) (hi : i ≤ n) :
    globallyMinimalAtom (deletedLanguage n) lt (normalizedFrame binaryFirst n i) := by
  intro c hc
  by_cases he : i=n
  · subst i
    cases binaryFirst <;> simpa [normalizedFrame,shortBinaryFrame,unaryFrame] using emptyFrame_min lt c
  · have hq := normalizedFrame_quotient binaryFirst n i hn hi
    rw [hq,if_neg he] at hc
    have hs : i+(n-i)=n := by omega
    cases binaryFirst with
    | false =>
      have ho : ¬ lt binaryOpen unaryOpen := horder
      simpa [normalizedFrame] using unaryFrame_normal_min lt hirr ho i (n-i) c (by rw [hs]; exact hc)
    | true =>
      have ho : ¬ lt unaryOpen binaryOpen := horder
      simpa [normalizedFrame] using binaryFrame_normal_min lt hirr ho i (n-i) c (by rw [hs]; exact hc)

theorem normalizedMarkedExpr_count (binaryFirst : Bool) {n : Nat} (A : MarkNT n) :
    opCount (normalizedMarkedExpr binaryFirst A) ≤ 8 := by
  cases hb : A.2 <;> simp [normalizedMarkedExpr,hb,hasUnaryExpr,allExpr,opCount]

theorem normalizedMarkedExpr_guard (binaryFirst : Bool) {n : Nat} (A : MarkNT n) :
    guarded (normalizedMarkedExpr binaryFirst A) := by
  cases hb : A.2 <;> simp [normalizedMarkedExpr,hb,guarded]

theorem normalizedMarkedExpr_denote (binaryFirst : Bool) (k : Nat) (hk : 1 ≤ k)
    (A : MarkNT (k+1)) :
    denote (deletedLanguage (k+1)) (normalizedMarkedExpr binaryFirst A)=
      denote (deletedLanguage (k+1)) (markedExpr A) := by
  have he : contextQuotient (deletedLanguage (k+1)) (normalizedFrame binaryFirst (k+1) (markLevel A)) =
      contextQuotient (deletedLanguage (k+1)) (unaryFrame (k+1-markLevel A)) := by
    rw [normalizedFrame_quotient binaryFirst _ _ (by omega) (markLevel_le A)]
    exact (normalizedFrame_quotient false _ _ (by omega) (markLevel_le A)).symm
  cases hb : A.2 <;> simp [normalizedMarkedExpr,markedExpr,hb,denote,he]

theorem normalizedMarkedExpr_spp (binaryFirst : Bool) (k : Nat) (hk : 1 ≤ k) :
    SoundPrefixedPoint (markRules (k+1)) {markedStart k}
      (fun A => denote (deletedLanguage (k+1)) (normalizedMarkedExpr binaryFirst A)) := by
  have he : (fun A : MarkNT (k+1) =>
      denote (deletedLanguage (k+1)) (normalizedMarkedExpr binaryFirst A)) =
      (fun A => denote (deletedLanguage (k+1)) (markedExpr A)) := by
    funext A
    exact normalizedMarkedExpr_denote binaryFirst k hk A
  rw [he]
  exact markedExpr_spp k

theorem normalized_atom_cover (binaryFirst : Bool) (n : Nat) (hn : 2 ≤ n) :
    ∃ d∈deletedLanguage n, d.length≤(n+1)^2 ∧
      ∀ A : MarkNT n, normalizedFrame binaryFirst n (markLevel A)∈
        ContextsOf ({d} : Set (Word Letter)) := by
  cases binaryFirst with
  | false => simpa [normalizedFrame] using unary_atom_cover n (by omega)
  | true => simpa [normalizedFrame] using binary_atom_cover n hn

theorem normalized_expression_presentation (binaryFirst : Bool) (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (horder : if binaryFirst then ¬ lt unaryOpen binaryOpen else ¬ lt binaryOpen unaryOpen)
    (k : Nat) (hk : 1 ≤ k) (Γ : Set (ExtendedOp Letter))
    (hinter : ExtendedOp.inter∈Γ) (hcompl : ExtendedOp.compl∈Γ)
    (hempty : ExtendedOp.empty∈Γ) (hconcat : ExtendedOp.concat∈Γ)
    (hletter : ExtendedOp.letter unaryOpen∈Γ) (b : Nat) (hb : 8 ≤ b) :
    ∃ d∈deletedLanguage (k+1), d.length≤(k+2)^2 ∧
      SoundPrefixedPoint (markRules (k+1)) {markedStart k}
        (fun A => denote (deletedLanguage (k+1)) (normalizedMarkedExpr binaryFirst A)) ∧
      ∀ A : MarkNT (k+1),
        normalizedMarkedExpr binaryFirst A∈labels (ContextsOf ({d} : Set (Word Letter))) Γ b ∧
        globallyMinimalAtom (deletedLanguage (k+1)) lt (normalizedFrame binaryFirst (k+1) (markLevel A)) := by
  obtain ⟨d,hd,hlen,hcover⟩ := normalized_atom_cover binaryFirst (k+1) (by omega)
  refine ⟨d,hd,hlen,normalizedMarkedExpr_spp binaryFirst k hk,?_⟩
  intro A
  refine ⟨⟨normalizedMarkedExpr_guard binaryFirst A,?_,
    (normalizedMarkedExpr_count binaryFirst A).trans hb⟩,
    normalizedFrame_min binaryFirst lt hirr horder _ _ (by omega) (markLevel_le A)⟩
  cases ha : A.2 <;>
    simp [normalizedMarkedExpr,ha,uses,hasUnaryExpr,allExpr,hinter,hcompl,hempty,hconcat,hletter,hcover A]

end KuriyamaMathlib.BracketedDoubling
