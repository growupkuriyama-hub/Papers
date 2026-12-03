import KuriyamaMathlib.Paper09.TaggedFamily
import KuriyamaMathlib.Families.MarkedCFG

/-! Paper 09 thm:tagged (a) (Theorem 6.10(a), IJFCS numbering).

The grammar: the productions of `H_n` (`markRules n`, terminals lifted
into `Letter ⊕ Tag`) and a new initial symbol `S` (`none`) with
`S → (E_n,ζ)` and `S → t_A A` for every label `A`, where `t_A = t_i`
(`# a^i #`) for a marked label of level `i` and `t'_i` (`$ a^i $`) for
an unmarked one.  Every nonterminal is described by one context:
`S` by `(ε,ε)` and `A` by `(t_A, ε)`; the component equals the yield
(strong 1-context presentation).  Here `|N| = 2n+1`, right-hand sides have
length at most `n+3` and contexts length at most `n+2`. -/
namespace KuriyamaMathlib.TaggedDoubling
open LeanCfgProject.TCS1
open BracketedDoubling

variable (k : Nat)

/-- The tag of a label: `#` for marked, `$` for unmarked. -/
def tagOf {n : Nat} (A : MarkNT n) : Tag := if A.2 then Tag.hash else Tag.dollar

def liftSym {n : Nat} : MixedSymbol (MarkNT n) BracketedDoubling.Letter →
    MixedSymbol (Option (MarkNT n)) TLetter
  | .inl A => .inl (some A)
  | .inr c => .inr (Sum.inl c)

def tagSyms {n : Nat} (t : Tag) (i : Nat) : List (MixedSymbol (Option (MarkNT n)) TLetter) :=
  (tagWord t i).map Sum.inr

inductive TRules : Option (MarkNT (k + 1)) → List (MixedSymbol (Option (MarkNT (k + 1))) TLetter) → Prop
  | lift (A : MarkNT (k + 1)) (rhs : List (MixedSymbol (MarkNT (k + 1)) BracketedDoubling.Letter))
      (h : markRules (k + 1) A rhs) : TRules (some A) (rhs.map liftSym)
  | top : TRules none [.inl (some (markedStart k))]
  | tagged (A : MarkNT (k + 1)) : TRules none (tagSyms (tagOf A) (markLevel A) ++ [.inl (some A)])

def tctx : Option (MarkNT (k + 1)) → Context TLetter
  | none => ([], [])
  | some A => (tagWord (tagOf A) (markLevel A), [])

variable {k}

theorem markFamily_marked {n : Nat} (A : MarkNT n) (h : A.2 = true) :
    markFamily A = deletedLanguage (markLevel A) := by
  rw [markFamily_eq_fiber, h, marked_fiber]

theorem markFamily_unmarked {n : Nat} (A : MarkNT n) (h : A.2 = false) :
    markFamily A = {cleanWord (markLevel A)} := by
  rw [markFamily_eq_fiber, h, unmarked_fiber]

theorem markFamily_markedStart : markFamily (markedStart k) = deletedLanguage (k + 1) := by
  rw [markFamily_marked _ rfl, markedStart_level]

/-! Realizations with lifted right-hand sides. -/

theorem rhs_lift_forward {n : Nat} (X : Option (MarkNT n) → Set (Word TLetter))
    (Y : MarkNT n → Set (Word BracketedDoubling.Letter))
    (hXY : ∀ A w, w ∈ Y A → lift w ∈ X (some A)) :
    ∀ (rhs : List (MixedSymbol (MarkNT n) BracketedDoubling.Letter)) (w : Word BracketedDoubling.Letter),
      RhsRealizes Y rhs w → RhsRealizes X (rhs.map liftSym) (lift w) := by
  intro rhs
  induction rhs with
  | nil =>
    intro w hw
    have he : w = [] := hw
    subst he
    rfl
  | cons s rhs ih =>
    intro w hw
    cases s with
    | inl A =>
      obtain ⟨x, y, rfl, hx, hy⟩ := hw
      exact ⟨lift x, lift y, lift_append x y, hXY A x hx, ih y hy⟩
    | inr c =>
      obtain ⟨y, rfl, hy⟩ := hw
      exact ⟨lift y, rfl, ih y hy⟩

theorem rhs_lift_backward {n : Nat} (X : Option (MarkNT n) → Set (Word TLetter))
    (Y : MarkNT n → Set (Word BracketedDoubling.Letter))
    (hXY : ∀ A v, v ∈ X (some A) → ∃ v', v = lift v' ∧ v' ∈ Y A) :
    ∀ (rhs : List (MixedSymbol (MarkNT n) BracketedDoubling.Letter)) (w : Word TLetter),
      RhsRealizes X (rhs.map liftSym) w → ∃ w', w = lift w' ∧ RhsRealizes Y rhs w' := by
  intro rhs
  induction rhs with
  | nil =>
    intro w hw
    have he : w = [] := hw
    exact ⟨[], he, rfl⟩
  | cons s rhs ih =>
    intro w hw
    cases s with
    | inl A =>
      obtain ⟨x, y, rfl, hx, hy⟩ := hw
      obtain ⟨x', rfl, hx'⟩ := hXY A x hx
      obtain ⟨y', rfl, hy'⟩ := ih y hy
      exact ⟨x' ++ y', (lift_append x' y').symm, x', y', rfl, hx', hy'⟩
    | inr c =>
      obtain ⟨y, rfl, hy⟩ := hw
      obtain ⟨y', rfl, hy'⟩ := ih y hy
      exact ⟨c :: y', rfl, y', rfl, hy'⟩

theorem rhs_terminal_prefix {N : Type _} (X : N → Set (Word TLetter)) :
    ∀ (u : Word TLetter) (rest : List (MixedSymbol N TLetter)) (w : Word TLetter),
      RhsRealizes X (u.map Sum.inr ++ rest) w ↔ ∃ w', w = u ++ w' ∧ RhsRealizes X rest w' := by
  intro u
  induction u with
  | nil =>
    intro rest w
    simp
  | cons c u ih =>
    intro rest w
    constructor
    · rintro ⟨y, rfl, hy⟩
      obtain ⟨w', rfl, hw'⟩ := (ih rest y).mp hy
      exact ⟨w', rfl, hw'⟩
    · rintro ⟨w', rfl, hw'⟩
      exact ⟨u ++ w', rfl, (ih rest _).mpr ⟨w', rfl, hw'⟩⟩

/-! Tag cancellation. -/

theorem replicate_tag_cancel (t t' : Tag) :
    ∀ (i j : Nat) (y y' : Word TLetter),
      List.replicate i (Sum.inl Letter.leaf) ++ [Sum.inr t] ++ y =
        List.replicate j (Sum.inl Letter.leaf) ++ [Sum.inr t'] ++ y' →
      i = j ∧ t = t' ∧ y = y' := by
  intro i
  induction i with
  | zero =>
    intro j y y' h
    cases j with
    | zero =>
      obtain ⟨h₁, h₂⟩ := List.cons.inj h
      exact ⟨rfl, Sum.inr.inj h₁, h₂⟩
    | succ j => exact absurd (List.cons.inj h).1 Sum.inr_ne_inl
  | succ i ih =>
    intro j y y' h
    cases j with
    | zero => exact absurd (List.cons.inj h).1 Sum.inl_ne_inr
    | succ j =>
      have h' : List.replicate i (Sum.inl Letter.leaf) ++ [Sum.inr t] ++ y =
          List.replicate j (Sum.inl Letter.leaf) ++ [Sum.inr t'] ++ y' := (List.cons.inj h).2
      obtain ⟨h₁, h₂, h₃⟩ := ih j y y' h'
      exact ⟨by rw [h₁], h₂, h₃⟩

theorem tag_cancel (t t' : Tag) (i j : Nat) (y y' : Word TLetter)
    (h : tagWord t i ++ y = tagWord t' j ++ y') : t = t' ∧ i = j ∧ y = y' := by
  obtain ⟨h₁, h₂⟩ := List.cons.inj h
  have ht : t = t' := Sum.inr.inj h₁
  subst ht
  obtain ⟨hi, -, hy⟩ := replicate_tag_cancel t t i j y y' (by simpa [tagWord] using h₂)
  exact ⟨rfl, hi, hy⟩

theorem lift_ne_tag (w : Word BracketedDoubling.Letter) (t : Tag) (i : Nat) (y : Word TLetter) :
    lift w ≠ tagWord t i ++ y := by
  intro h
  cases w with
  | nil => simp [lift, tagWord] at h
  | cons c w => simp [lift, tagWord] at h

/-! Labels of each level. -/

theorem exists_marked_label (n i : Nat) (h₁ : 1 ≤ i) (h₂ : i ≤ n) :
    ∃ A : MarkNT n, markLevel A = i ∧ A.2 = true :=
  ⟨(⟨i - 1, by omega⟩, true), by simp [markLevel] <;> omega, rfl⟩

theorem exists_unmarked_label (n i : Nat) (h : i < n) :
    ∃ A : MarkNT n, markLevel A = i ∧ A.2 = false :=
  ⟨(⟨i, h⟩, false), by simp [markLevel], rfl⟩

/-- `t_A y ∈ M♯_n` exactly when `y` is the lift of a word of the family of
`A`. -/
theorem tagged_context_iff (A : MarkNT (k + 1)) (y : Word TLetter) :
    tagWord (tagOf A) (markLevel A) ++ y ∈ taggedLanguage (k + 1) ↔ y ∈ lift '' markFamily A := by
  constructor
  · rintro ((⟨w, -, hw⟩ | ⟨i, -, -, y', hy', he⟩) | ⟨i, -, he⟩)
    · exact absurd hw (lift_ne_tag w _ _ y)
    · obtain ⟨ht, hi, rfl⟩ := tag_cancel _ _ _ _ _ _ he
      have hA : A.2 = true := by
        unfold tagOf at ht
        cases h : A.2 <;> simp [h] at ht ⊢
      rw [markFamily_marked A hA, hi]
      exact ⟨y', hy', rfl⟩
    · obtain ⟨ht, hi, rfl⟩ := tag_cancel _ _ _ _ _ _ he
      have hA : A.2 = false := by
        unfold tagOf at ht
        cases h : A.2 <;> simp [h] at ht ⊢
      rw [markFamily_unmarked A hA, hi]
      exact ⟨_, rfl, rfl⟩
  · rintro ⟨y', hy', rfl⟩
    cases hA : A.2 with
    | true =>
      rw [markFamily_marked A hA] at hy'
      have hpos := markLevel_marked_pos A hA
      have hle := markLevel_le A
      refine Or.inl (Or.inr ⟨markLevel A, hpos, hle, y', hy', ?_⟩)
      simp [tagOf, hA]
    | false =>
      rw [markFamily_unmarked A hA] at hy'
      have he : y' = cleanWord (markLevel A) := hy'
      subst he
      refine Or.inr ⟨markLevel A, markLevel_unmarked_lt A hA, ?_⟩
      simp [tagOf, hA]

/-! The yield of the tagged grammar. -/

def TYield : Option (MarkNT (k + 1)) → Set (Word TLetter)
  | none => taggedLanguage (k + 1)
  | some A => lift '' markFamily A

theorem TYield_closed : GrammarClosed (TRules k) (TYield (k := k)) := by
  intro B w hw
  obtain ⟨rhs, hr, hd⟩ := hw
  cases hr with
  | lift A rhs h =>
    obtain ⟨w', rfl, hw'⟩ := rhs_lift_backward (TYield (k := k)) markFamily
      (fun A v hv => by obtain ⟨v', hv', rfl⟩ := hv; exact ⟨v', rfl, hv'⟩) rhs w hd
    exact ⟨w', markRules_closed (k + 1) A ⟨rhs, h, hw'⟩, rfl⟩
  | top =>
    obtain ⟨x, y, rfl, hx, rfl⟩ := hd
    obtain ⟨x', hx', rfl⟩ := hx
    rw [markFamily_markedStart] at hx'
    exact Or.inl (Or.inl ⟨x', hx', by simp⟩)
  | tagged A =>
    obtain ⟨w', rfl, hw'⟩ := (rhs_terminal_prefix (TYield (k := k)) _ _ w).mp hd
    obtain ⟨x, y, rfl, hx, rfl⟩ := hw'
    rw [List.append_nil]
    exact (tagged_context_iff A x).mpr hx

theorem markFamily_subset_least (A : MarkNT (k + 1)) :
    lift '' markFamily A ⊆ LeastClosedLanguage (TRules k) (some A) := by
  have hcl : GrammarClosed (markRules (k + 1))
      (fun A => {w | lift w ∈ LeastClosedLanguage (TRules k) (some A)}) := by
    intro A w hw
    obtain ⟨rhs, hr, hd⟩ := hw
    exact leastClosed_closed (TRules k) (some A) ⟨_, TRules.lift A rhs hr,
      rhs_lift_forward _ _ (fun B v hv => hv) rhs w hd⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [← markRules_yield] at hw
  exact leastClosed_subset _ hcl A hw

theorem TRules_least (B : Option (MarkNT (k + 1))) :
    LeastClosedLanguage (TRules k) B = TYield B := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ TYield_closed B
  · cases B with
    | some A => exact markFamily_subset_least A
    | none =>
      have htag : ∀ (A : MarkNT (k + 1)) (y : Word BracketedDoubling.Letter), y ∈ markFamily A →
          tagWord (tagOf A) (markLevel A) ++ lift y ∈ LeastClosedLanguage (TRules k) none := by
        intro A y hy
        have hl := markFamily_subset_least A ⟨y, hy, rfl⟩
        exact leastClosed_closed (TRules k) none ⟨_, TRules.tagged A,
          (rhs_terminal_prefix _ _ _ _).mpr ⟨lift y, rfl, lift y, [], by simp, hl, rfl⟩⟩
      rintro w ((⟨y, hy, rfl⟩ | ⟨i, hi₁, hi₂, y, hy, rfl⟩) | ⟨i, hi, rfl⟩)
      · rw [← markFamily_markedStart] at hy
        have hl := markFamily_subset_least (markedStart k) ⟨y, hy, rfl⟩
        exact leastClosed_closed (TRules k) none ⟨_, TRules.top, ⟨lift y, [], by simp, hl, rfl⟩⟩
      · obtain ⟨A, hlev, hA⟩ := exists_marked_label (k + 1) i hi₁ hi₂
        have h := htag A y (by rw [markFamily_marked A hA, hlev]; exact hy)
        simpa [tagOf, hA, hlev] using h
      · obtain ⟨A, hlev, hA⟩ := exists_unmarked_label (k + 1) i hi
        have h := htag A (cleanWord i) (by rw [markFamily_unmarked A hA, hlev]; exact Set.mem_singleton _)
        simpa [tagOf, hA, hlev] using h

theorem TRules_language : grammarLanguage (TRules k) {none} = taggedLanguage (k + 1) := by
  ext w
  constructor
  · rintro ⟨B, hB, hw⟩
    have he : B = none := hB
    subst he
    rw [TRules_least] at hw
    exact hw
  · intro hw
    exact ⟨none, rfl, by rw [TRules_least]; exact hw⟩

/-- Theorem 6.10(a), semantics: an untyped strong 1-context presentation of
`M♯_n`: every component `L(G,B)` is the set of words accepted in the one
context of `B`. -/
theorem tagged_strong_one_context (B : Option (MarkNT (k + 1))) :
    LeastClosedLanguage (TRules k) B =
      exemplars (grammarLanguage (TRules k) {none}) {tctx k B} := by
  rw [TRules_language, TRules_least]
  ext y
  constructor
  · intro hy c hc
    have he : c = tctx k B := hc
    subst he
    cases B with
    | none => simpa [tctx, TYield] using hy
    | some A => simpa [tctx] using (tagged_context_iff A y).mpr hy
  · intro hy
    have h := hy (tctx k B) rfl
    cases B with
    | none => simpa [tctx, TYield] using h
    | some A => exact (tagged_context_iff A y).mp (by simpa [tctx] using h)

/-- The component family is an SPP of the grammar (the least family). -/
theorem tagged_context_spp :
    SoundPrefixedPoint (TRules k) {none}
      (fun B => exemplars (grammarLanguage (TRules k) {none}) {tctx k B}) := by
  have he : (fun B => exemplars (grammarLanguage (TRules k) {none}) {tctx k B}) =
      LeastClosedLanguage (TRules k) := by
    funext B
    exact (tagged_strong_one_context B).symm
  rw [he]
  exact ⟨leastClosed_closed _, rfl⟩

/-- Theorem 6.10(a), parameters: `|N| = 2n+1`, `ρ ≤ n+3`, `ℓ ≤ n+2`
(`n = k+1`). -/
theorem tagged_parameters :
    Fintype.card (Option (MarkNT (k + 1))) = 2 * (k + 1) + 1 ∧
    (∀ B rhs, TRules k B rhs → rhs.length ≤ (k + 1) + 3) ∧
    (∀ B, (tctx k B).1.length + (tctx k B).2.length ≤ (k + 1) + 2) := by
  refine ⟨by rw [Fintype.card_option, markNT_card], ?_, ?_⟩
  · intro B rhs hr
    cases hr with
    | lift A rhs h =>
      have := markRules_rhs_bound (k + 1) A rhs h
      simp only [List.length_map]
      omega
    | top => simp
    | tagged A =>
      have := markLevel_le A
      simp [tagSyms, tagWord]
      omega
  · intro B
    cases B with
    | none => simp [tctx]
    | some A =>
      have := markLevel_le A
      simp [tctx, tagWord]
      omega

end KuriyamaMathlib.TaggedDoubling
