import KuriyamaMathlib.Paper09.FlatIdealPresentation
import KuriyamaMathlib.Paper09.ObservationDuality
import KuriyamaMathlib.Families.MarkObservation
import KuriyamaMathlib.Families.SingletonKernels

/-! Manuscript rem:Ln-sU, the two small presentations of L_n.

(1) Refining G_n (`levelRules h`, initial level `h`) by the mark observer
s_U (`markObs`) as in lem:product gives an s_U-typed grammar for L_n with
the strong 1-FCP: the context of `(E_i, ν)` is `unaryFrame (h-i)`, of length
`2(h-i) ≤ 2h`.  It has at most `3(h+1)` nonterminals and productions of total
length at most `135(2h+1)`.

(2) Refining G_n by the length modulo 2 gives a strong 1-FKP grammar with
the kernel `u_i` (odd type) or `[u_{i-1}u_{i-1}]` (even type, `i ≥ 1`);
every word of L(G_n,E_i) has the same contexts (lem:nodes). -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open scoped BigOperators
open Letter

/-! ### Common facts -/

/-- All words of `L(G_n,E_i)` have the same contexts in `L_n` (lem:nodes). -/
theorem closure_singleton_level (h i : Nat) (hi : i ≤ h) (w : Word Letter)
    (hw : w ∈ fullLanguage i) : closure (fullLanguage h) {w} = fullLanguage i := by
  have hf := fullLanguage_singleton_frame i (h-i)
  rw [show i + (h-i) = h by omega] at hf
  apply Set.Subset.antisymm
  · have hw' : w ∈ exemplars (fullLanguage h) {unaryFrame (h-i)} := by
      rw [hf]
      exact hw
    rw [← hf]
    exact singleton_closure_in_frame _ _ _ (hw' (unaryFrame (h-i)) (by simp))
  · intro x hx c hc
    exact fullLanguage_replace h i c.1 c.2 w x hw hx (hc _ (by simp))

theorem level_frame (h i : Nat) (hi : i ≤ h) :
    exemplars (fullLanguage h) {unaryFrame (h-i)} = fullLanguage i := by
  have hf := fullLanguage_singleton_frame i (h-i)
  rwa [show i + (h-i) = h by omega] at hf

/-- Explicit cover of the productions of G_n (without S₀). -/
def levelBaseProductions (h : Nat) :
    Finset (Fin (h+1) × List (MixedSymbol (Fin (h+1)) Letter)) :=
  {((0 : Fin (h+1)),[Sum.inr Letter.leaf])} ∪
  (Finset.univ.image (fun B : Fin h =>
    (B.succ,[Sum.inr unaryOpen,Sum.inl B.castSucc,Sum.inr unaryClose]))) ∪
  (Finset.univ.image (fun B : Fin h =>
    (B.succ,[Sum.inr binaryOpen,Sum.inl B.castSucc,Sum.inl B.castSucc,Sum.inr binaryClose])))

theorem levelBase_covers (h : Nat) (A : Fin (h+1))
    (rhs : List (MixedSymbol (Fin (h+1)) Letter)) (hr : levelRules h A rhs) :
    (A,rhs) ∈ levelBaseProductions h := by
  unfold levelBaseProductions
  rcases hr with ⟨hA,rfl⟩ | ⟨B,hAB,rfl | rfl⟩
  · have hA' : A = 0 := Fin.ext (by simpa using hA)
    subst hA'
    simp
  · have hB : B.val < h := by have := A.isLt; omega
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    refine Or.inl (Or.inr ⟨⟨B.val,hB⟩,?_⟩)
    have h1 : (⟨B.val,hB⟩ : Fin h).succ = A := Fin.ext (by simp [hAB])
    have h2 : (⟨B.val,hB⟩ : Fin h).castSucc = B := Fin.ext (by simp)
    rw [h1,h2]
  · have hB : B.val < h := by have := A.isLt; omega
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    refine Or.inr ⟨⟨B.val,hB⟩,?_⟩
    have h1 : (⟨B.val,hB⟩ : Fin h).succ = A := Fin.ext (by simp [hAB])
    have h2 : (⟨B.val,hB⟩ : Fin h).castSucc = B := Fin.ext (by simp)
    rw [h1,h2]

theorem levelBase_sound (h : Nat) (p : Fin (h+1) × List (MixedSymbol (Fin (h+1)) Letter))
    (hp : p ∈ levelBaseProductions h) : ntCount p.2 ≤ 2 ∧ p.2.length ≤ 4 := by
  unfold levelBaseProductions at hp
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
    true_and] at hp
  rcases hp with (rfl | ⟨B,rfl⟩) | ⟨B,rfl⟩ <;> simp [ntCount]

theorem levelBase_card (h : Nat) : (levelBaseProductions h).card ≤ 2*h+1 := by
  unfold levelBaseProductions
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le
    ({((0 : Fin (h+1)),[Sum.inr Letter.leaf])} :
      Finset (Fin (h+1) × List (MixedSymbol (Fin (h+1)) Letter)))
    (Finset.univ.image (fun B : Fin h =>
      (B.succ,[Sum.inr unaryOpen,Sum.inl B.castSucc,Sum.inr unaryClose])))
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin h)))
    (f := fun B : Fin h =>
      ((B.succ : Fin (h+1)),
        ([Sum.inr unaryOpen,Sum.inl B.castSucc,Sum.inr unaryClose] :
          List (MixedSymbol (Fin (h+1)) Letter))))
  have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin h)))
    (f := fun B : Fin h =>
      ((B.succ : Fin (h+1)),
        ([Sum.inr binaryOpen,Sum.inl B.castSucc,Sum.inl B.castSucc,Sum.inr binaryClose] :
          List (MixedSymbol (Fin (h+1)) Letter))))
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h1 h2 h3
  omega

theorem levelBase_length (h : Nat) :
    productionLength (levelBaseProductions h) ≤ (2*h+1) * 5 :=
  (productionLength_le_card_mul _ 4 (fun p hp => (levelBase_sound h p hp).2)).trans
    (Nat.mul_le_mul_right _ (levelBase_card h))

theorem levelRules_rhs_le (h : Nat) (A : Fin (h+1))
    (rhs : List (MixedSymbol (Fin (h+1)) Letter)) (hr : levelRules h A rhs) :
    rhs.length ≤ 4 :=
  (levelBase_sound h (A,rhs) (levelBase_covers h A rhs hr)).2

/-! ### (1) The mark observer s_U -/

def markOk (h : Nat) : Fin (h+1) → Option Bool → Prop := fun _ _ => True

abbrev MarkLnNT (h : Nat) := AllowedNT (markOk h)

noncomputable instance (h : Nat) : Fintype (MarkLnNT h) := Fintype.ofFinite _

def markLnRules (h : Nat) : MixedRules (MarkLnNT h) Letter :=
  allowedRules (levelRules h) markObs none markMul (markOk h)

def markLnInitial (h : Nat) : Set (MarkLnNT h) :=
  allowedInitial {Fin.last h} (markOk h)

def markLnFrames (h : Nat) (A : MarkLnNT h) : Finset (Context Letter) :=
  {unaryFrame (h - A.val.1.val)}

theorem markObs_nil : markObs [] = none := by simp [markObs]

theorem markLn_language (h : Nat) :
    grammarLanguage (markLnRules h) (markLnInitial h) = fullLanguage h := by
  unfold markLnRules markLnInitial
  rw [allowed_language (levelRules h) {Fin.last h} markObs none markMul (markOk h)
    markObs_nil markObs_append (fun _ _ _ => trivial), levelRules_initial_language]

theorem markLn_typed (h : Nat) :
    RuleFiberConsistent (markLnRules h) markObs (fun A => A.val.2) :=
  allowedRules_typed _ _ _ _ _ markObs_nil markObs_append

/-- rem:Ln-sU (1): the s_U-typed strong 1-FCP, with the context `unaryFrame (h-i)`. -/
theorem markLn_strong (h : Nat) (A : MarkLnNT h) :
    LeastClosedLanguage (markLnRules h) A =
      exemplars (grammarLanguage (markLnRules h) (markLnInitial h))
        (↑(markLnFrames h A) : Set (Context Letter)) ∩ fiber markObs A.val.2 := by
  have hy : LeastClosedLanguage (markLnRules h) A =
      LeastClosedLanguage (levelRules h) A.val.1 ∩ fiber markObs A.val.2 :=
    allowed_yield (levelRules h) markObs none markMul (markOk h)
      markObs_nil markObs_append (fun _ _ _ => trivial) A
  rw [hy, markLn_language, levelRules_language]
  simp only [markLnFrames, Finset.coe_singleton]
  rw [level_frame h A.val.1.val (by have := A.val.1.isLt; omega)]

theorem markLn_strongFrame (h : Nat) :
    StrongFrame (markLnRules h) (markLnInitial h) markObs (fun A => A.val.2) 1 := by
  intro A
  exact ⟨markLnFrames h A,by simp [markLnFrames],markLn_strong h A⟩

theorem markLn_frame_length (h : Nat) (A : MarkLnNT h) (c : Context Letter)
    (hc : c ∈ markLnFrames h A) : c.1.length + c.2.length ≤ 2*h := by
  have hc' : c = unaryFrame (h - A.val.1.val) := by simpa [markLnFrames] using hc
  subst hc'
  rw [unaryFrame_length]
  omega

theorem markLn_nt_card (h : Nat) : Fintype.card (MarkLnNT h) ≤ 3*(h+1) := by
  classical
  have := Fintype.card_subtype_le (fun A : Fin (h+1) × Option Bool => markOk h A.1 A.2)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    Fintype.card_bool] at this
  have he : Fintype.card (MarkLnNT h) =
      Fintype.card {A : Fin (h+1) × Option Bool // markOk h A.1 A.2} :=
    Fintype.card_congr (Equiv.refl _)
  omega

theorem markLn_rhs_bound (h : Nat) (A : MarkLnNT h)
    (rhs : List (MixedSymbol (MarkLnNT h) Letter)) (hr : markLnRules h A rhs) :
    rhs.length ≤ 4 := by
  have := levelRules_rhs_le h A.val.1 _ hr.1
  simpa only [List.length_map] using this

theorem markLn_production_length (h : Nat) :
    ∃ P : Finset (MarkLnNT h × List (MixedSymbol (MarkLnNT h) Letter)),
      (∀ A rhs, (A,rhs) ∈ P ↔ markLnRules h A rhs) ∧
      productionLength P ≤ 135 * (2*h+1) := by
  obtain ⟨P,hP,hl⟩ := allowed_production_length_bound (levelRules h) markObs none markMul
    (markOk h) (levelBaseProductions h) (levelBase_covers h) 2
    (fun p hp => (levelBase_sound h p hp).1)
  refine ⟨P,hP,?_⟩
  simp only [Fintype.card_option, Fintype.card_bool] at hl
  have := levelBase_length h
  omega

/-- rem:Ln-sU (1), assembled. -/
theorem markLn_presentation (h : Nat) :
    grammarLanguage (markLnRules h) (markLnInitial h) = fullLanguage h ∧
    RuleFiberConsistent (markLnRules h) markObs (fun A => A.val.2) ∧
    StrongFrame (markLnRules h) (markLnInitial h) markObs (fun A => A.val.2) 1 ∧
    (∀ A, ∀ c ∈ markLnFrames h A, c.1.length + c.2.length ≤ 2*h) ∧
    Fintype.card (MarkLnNT h) ≤ 3*(h+1) ∧
    (∀ A rhs, markLnRules h A rhs → rhs.length ≤ 4) ∧
    ∃ P : Finset (MarkLnNT h × List (MixedSymbol (MarkLnNT h) Letter)),
      (∀ A rhs, (A,rhs) ∈ P ↔ markLnRules h A rhs) ∧
      productionLength P ≤ 135 * (2*h+1) :=
  ⟨markLn_language h,markLn_typed h,markLn_strongFrame h,markLn_frame_length h,
    markLn_nt_card h,markLn_rhs_bound h,markLn_production_length h⟩

/-! ### (2) Length modulo 2 -/

def parityObs (w : Word Letter) : ZMod 2 := (w.length : ZMod 2)

theorem parityObs_nil : parityObs [] = 0 := by simp [parityObs]

theorem parityObs_append (x y : Word Letter) :
    parityObs (x ++ y) = parityObs x + parityObs y := by
  simp [parityObs]

/-- Level 0 has only the odd type. -/
def parOk (h : Nat) : Fin (h+1) → ZMod 2 → Prop := fun A ν => A.val = 0 → ν = 1

abbrev ParLnNT (h : Nat) := AllowedNT (parOk h)

noncomputable instance (h : Nat) : Fintype (ParLnNT h) := Fintype.ofFinite _

def parLnRules (h : Nat) : MixedRules (ParLnNT h) Letter :=
  allowedRules (levelRules h) parityObs 0 (· + ·) (parOk h)

def parLnInitial (h : Nat) : Set (ParLnNT h) :=
  allowedInitial {Fin.last h} (parOk h)

/-- The word `[u_j u_j]` of level `j+1`. -/
def binWord (j : Nat) : Word Letter :=
  [binaryOpen] ++ unaryWord j ++ unaryWord j ++ [binaryClose]

theorem binWord_mem (j : Nat) : binWord j ∈ fullLanguage (j+1) :=
  ⟨Tree.binary (unaryTree j) (unaryTree j),by simp [Tree.serialize, binWord, unaryWord]⟩

theorem binWord_length (j : Nat) : (binWord j).length = 4*j+4 := by
  simp only [binWord, List.length_append, List.length_singleton, unaryWord_length]
  omega

private theorem two_eq_zero : (2 : ZMod 2) = 0 := rfl

theorem parity_unaryWord (i : Nat) : parityObs (unaryWord i) = 1 := by
  simp only [parityObs, unaryWord_length]
  push_cast
  rw [two_eq_zero]
  ring

theorem parity_binWord (j : Nat) : parityObs (binWord j) = 0 := by
  simp only [parityObs, binWord_length]
  push_cast
  rw [show (4 : ZMod 2) = 0 from rfl]
  ring

theorem level_zero_word {m : Nat} (t : Tree m) (hm : m = 0) :
    t.serialize = [Letter.leaf] := by
  cases t with
  | leaf => rfl
  | unary t => omega
  | binary l r => omega

theorem parOk_least (h : Nat) (A : Fin (h+1)) (w : Word Letter)
    (hw : w ∈ LeastClosedLanguage (levelRules h) A) : parOk h A (parityObs w) := by
  intro hA
  rw [levelRules_language] at hw
  obtain ⟨t,rfl⟩ := hw
  rw [level_zero_word t hA]
  rfl

/-- The kernel of `(E_i,ν)`: `u_i` for the odd type, `[u_{i-1}u_{i-1}]` for the even. -/
noncomputable def parKernel (h : Nat) (A : ParLnNT h) : Finset (Word Letter) := by
  classical
  exact if A.val.2 = 1 then {unaryWord A.val.1.val} else {binWord (A.val.1.val - 1)}

theorem parKernel_spec (h : Nat) (A : ParLnNT h) :
    ∃ w, parKernel h A = {w} ∧ w ∈ fullLanguage A.val.1.val ∧ parityObs w = A.val.2 := by
  classical
  by_cases hν : A.val.2 = 1
  · refine ⟨unaryWord A.val.1.val,by simp [parKernel,hν],unaryWord_mem _,?_⟩
    rw [parity_unaryWord,hν]
  · have hν0 : A.val.2 = 0 := by
      rcases (by decide : ∀ ν : ZMod 2, ν = 0 ∨ ν = 1) A.val.2 with h0 | h1
      · exact h0
      · exact False.elim (hν h1)
    have hi : A.val.1.val ≠ 0 := fun h0 => hν (A.property h0)
    obtain ⟨j,hj⟩ : ∃ j, A.val.1.val = j+1 := ⟨A.val.1.val - 1,by omega⟩
    refine ⟨binWord j,by simp [parKernel,hν,hj],?_,?_⟩
    · rw [hj]
      exact binWord_mem j
    · rw [parity_binWord,hν0]

theorem parLn_language (h : Nat) :
    grammarLanguage (parLnRules h) (parLnInitial h) = fullLanguage h := by
  unfold parLnRules parLnInitial
  rw [allowed_language (levelRules h) {Fin.last h} parityObs 0 (· + ·) (parOk h)
    parityObs_nil parityObs_append (parOk_least h), levelRules_initial_language]

theorem parLn_typed (h : Nat) :
    RuleFiberConsistent (parLnRules h) parityObs (fun A => A.val.2) :=
  allowedRules_typed _ _ _ _ _ parityObs_nil parityObs_append

/-- rem:Ln-sU (2): the strong 1-FKP with the kernels `u_i` and `[u_{i-1}u_{i-1}]`. -/
theorem parLn_strong (h : Nat) (A : ParLnNT h) :
    LeastClosedLanguage (parLnRules h) A =
      typedClosure (grammarLanguage (parLnRules h) (parLnInitial h))
        (↑(parKernel h A) : Set (Word Letter)) parityObs A.val.2 := by
  obtain ⟨w,hK,hw,_⟩ := parKernel_spec h A
  have hy : LeastClosedLanguage (parLnRules h) A =
      LeastClosedLanguage (levelRules h) A.val.1 ∩ fiber parityObs A.val.2 :=
    allowed_yield (levelRules h) parityObs 0 (· + ·) (parOk h)
      parityObs_nil parityObs_append (parOk_least h) A
  rw [hy, parLn_language, levelRules_language, hK, Finset.coe_singleton, typedClosure,
    closure_singleton_level h A.val.1.val (by have := A.val.1.isLt; omega) w hw]

theorem parLn_strongKernel (h : Nat) (A : ParLnNT h) :
    TypedKernelGenerated (grammarLanguage (parLnRules h) (parLnInitial h))
      (LeastClosedLanguage (parLnRules h) A) parityObs A.val.2 1 := by
  obtain ⟨w,hK,_,hp⟩ := parKernel_spec h A
  refine ⟨parKernel h A,by simp [hK],?_,parLn_strong h A⟩
  rw [hK,Finset.coe_singleton]
  intro x hx
  have hx' : x = w := hx
  subst hx'
  exact hp

theorem parKernel_length (h : Nat) (A : ParLnNT h) (w : Word Letter)
    (hw : w ∈ parKernel h A) : w.length ≤ 4*h+1 := by
  classical
  have hi := A.val.1.isLt
  by_cases hν : A.val.2 = 1
  · have hw' : w = unaryWord A.val.1.val := by simpa [parKernel,hν] using hw
    subst hw'
    rw [unaryWord_length]
    omega
  · have hw' : w = binWord (A.val.1.val - 1) := by simpa [parKernel,hν] using hw
    subst hw'
    have hne : A.val.1.val ≠ 0 := fun h0 => hν (A.property h0)
    rw [binWord_length]
    omega

/-- rem:Ln-sU (2), assembled. -/
theorem parLn_presentation (h : Nat) :
    grammarLanguage (parLnRules h) (parLnInitial h) = fullLanguage h ∧
    RuleFiberConsistent (parLnRules h) parityObs (fun A => A.val.2) ∧
    (∀ A, TypedKernelGenerated (grammarLanguage (parLnRules h) (parLnInitial h))
      (LeastClosedLanguage (parLnRules h) A) parityObs A.val.2 1) ∧
    (∀ A, ∀ w ∈ parKernel h A, w.length ≤ 4*h+1) ∧
    Fintype.card (ParLnNT h) ≤ 2*(h+1) ∧
    (∀ A rhs, parLnRules h A rhs → rhs.length ≤ 4) ∧
    ∃ P : Finset (ParLnNT h × List (MixedSymbol (ParLnNT h) Letter)),
      (∀ A rhs, (A,rhs) ∈ P ↔ parLnRules h A rhs) ∧
      productionLength P ≤ 40 * (2*h+1) := by
  refine ⟨parLn_language h,parLn_typed h,parLn_strongKernel h,parKernel_length h,?_,?_,?_⟩
  · classical
    have := Fintype.card_subtype_le (fun A : Fin (h+1) × ZMod 2 => parOk h A.1 A.2)
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at this
    have he : Fintype.card (ParLnNT h) =
        Fintype.card {A : Fin (h+1) × ZMod 2 // parOk h A.1 A.2} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  · intro A rhs hr
    have := levelRules_rhs_le h A.val.1 _ hr.1
    simpa only [List.length_map] using this
  · obtain ⟨P,hP,hl⟩ := allowed_production_length_bound (levelRules h) parityObs 0 (· + ·)
      (parOk h) (levelBaseProductions h) (levelBase_covers h) 2
      (fun p hp => (levelBase_sound h p hp).1)
    refine ⟨P,hP,?_⟩
    simp only [ZMod.card] at hl
    have := levelBase_length h
    omega

end KuriyamaMathlib.BracketedDoubling
