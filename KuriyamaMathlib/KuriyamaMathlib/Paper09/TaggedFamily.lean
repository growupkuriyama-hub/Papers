import KuriyamaMathlib.CFG.LeftCaptureLowerBound
import KuriyamaMathlib.Families.RightmostReplacement

/-! Paper 09 thm:tagged (b) (Theorem 6.10(b) of the IJFCS version).

`M♯_n = M_n ∪ ⋃_{1≤i≤n} t_i M_i ∪ {t'_i w*_i : 0 ≤ i < n}` over the five
letters of `BracketedDoubling` and two tag letters, with
`t_i = # a^i #` and `t'_i = $ a^i $` (`a` the leaf letter).  The set
`L^ζ_i` of the manuscript (marked terms of depth `i`) is
`deletedLanguage i`.  Every kernel presentation of `M♯_n`, untyped or typed
under any observer, has `2ρ|N|max(κ,1) ≥ 3·2^n-n-5`.

The general statement `tagged_left_capture` only uses that the extra words
begin with a tag letter, so it applies to any such tagged extension. -/
namespace KuriyamaMathlib.TaggedDoubling
open LeanCfgProject.TCS1
open BracketedDoubling
universe v z
variable {N : Type v} {M : Type z}

inductive Tag where
  | hash | dollar
  deriving DecidableEq, Fintype, Repr

abbrev TLetter := BracketedDoubling.Letter ⊕ Tag

def lift (w : Word BracketedDoubling.Letter) : Word TLetter := w.map Sum.inl

def tagWord (t : Tag) (i : Nat) : Word TLetter :=
  [Sum.inr t] ++ List.replicate i (Sum.inl Letter.leaf) ++ [Sum.inr t]

/-- The tagged family `M♯_n`. -/
def taggedLanguage (n : Nat) : Set (Word TLetter) :=
  lift '' deletedLanguage n ∪
  {w | ∃ i, 1 ≤ i ∧ i ≤ n ∧ ∃ y ∈ deletedLanguage i, w = tagWord Tag.hash i ++ lift y} ∪
  {w | ∃ i, i < n ∧ w = tagWord Tag.dollar i ++ lift (cleanWord i)}

/-- Words beginning with a tag letter. -/
def TagHeaded : Set (Word TLetter) := {w | ∃ t rest, w = Sum.inr t :: rest}

theorem lift_injective : Function.Injective lift := by
  intro x y h
  exact (List.map_inj_right (fun _ _ h => Sum.inl_injective h)).mp h

theorem lift_append (x y : Word BracketedDoubling.Letter) :
    lift (x ++ y) = lift x ++ lift y := by
  simp [lift]

theorem lift_split {y : Word TLetter} {T w : Word BracketedDoubling.Letter}
    (h : y ++ lift T = lift w) : ∃ y', y = lift y' ∧ w = y' ++ T := by
  obtain ⟨y', T', hw, hy, hT⟩ := List.map_eq_append_iff.mp h.symm
  refine ⟨y', hy.symm, ?_⟩
  have hT' : T' = T := lift_injective hT
  rw [hw, hT']

theorem head_inl_not_tagHeaded {y : Word TLetter} {a : BracketedDoubling.Letter}
    (hy : y.head? = some (Sum.inl a)) (rest : Word TLetter) :
    y ++ rest ∉ TagHeaded := by
  rintro ⟨t, r, he⟩
  cases y with
  | nil => simp at hy
  | cons b y =>
    simp only [List.cons_append, List.cons.injEq] at he
    simp only [List.head?_cons, Option.some.injEq] at hy
    rw [hy] at he
    exact Sum.inl_ne_inr he.1

/-- A tagged extension of a language with a capture condition satisfies
the capture condition of lem:capture-left. -/
theorem tagged_left_capture (L' : Set (Word TLetter)) (D : Set (Word BracketedDoubling.Letter))
    (Rw T T₀ : Word BracketedDoubling.Letter)
    (hc : CaptureCondition D Rw T T₀) (hR : Rw ≠ [])
    (hsub : lift '' D ⊆ L') (hext : L' ⊆ lift '' D ∪ TagHeaded) :
    LeftCaptureCondition L' (lift Rw) (lift T) (lift T₀) := by
  obtain ⟨a, Rt, rfl⟩ : ∃ a Rt, Rw = a :: Rt := by
    cases Rw with
    | nil => exact absurd rfl hR
    | cons a Rt => exact ⟨a, Rt, rfl⟩
  have hhead : (lift (a :: Rt)).head? = some (Sum.inl a) := rfl
  have hgood := ((hc (a :: Rt)).mpr rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [← lift_append]
    exact hsub ⟨_, hgood.1, rfl⟩
  · intro hm
    rcases hext hm with ⟨w, hw, he⟩ | htag
    · rw [← lift_append] at he
      have := lift_injective he
      rw [this] at hw
      exact hgood.2 hw
    · exact head_inl_not_tagHeaded hhead _ htag
  · intro y hyT hyT₀ hyh
    rw [hhead] at hyh
    rcases hext hyT with ⟨w, hw, he⟩ | htag
    · obtain ⟨y', rfl, hw'⟩ := lift_split he.symm
      rw [hw'] at hw
      have hbad : y' ++ T₀ ∉ D := by
        intro hd
        apply hyT₀
        rw [← lift_append]
        exact hsub ⟨_, hd, rfl⟩
      have := (hc y').mp ⟨hw, hbad⟩
      rw [this]
    · exact absurd htag (head_inl_not_tagHeaded hyh _)

theorem taggedLanguage_ext (n : Nat) :
    taggedLanguage n ⊆ lift '' deletedLanguage n ∪ TagHeaded := by
  rintro w ((hw | ⟨i, _, _, y, _, rfl⟩) | ⟨i, _, rfl⟩)
  · exact Or.inl hw
  · exact Or.inr ⟨Tag.hash, _, rfl⟩
  · exact Or.inr ⟨Tag.dollar, _, rfl⟩

theorem taggedLanguage_finite (n : Nat) : (taggedLanguage n).Finite := by
  have h₁ : (lift '' deletedLanguage n).Finite := (deletedLanguage_finite n).image _
  have h₂ : {w | ∃ i, 1 ≤ i ∧ i ≤ n ∧ ∃ y ∈ deletedLanguage i,
      w = tagWord Tag.hash i ++ lift y}.Finite := by
    apply ((Set.finite_Iic n).biUnion
      (fun i _ => (deletedLanguage_finite i).image (fun y => tagWord Tag.hash i ++ lift y))).subset
    rintro w ⟨i, _, hi, y, hy, rfl⟩
    exact Set.mem_biUnion (show i ∈ Set.Iic n from hi) ⟨y, hy, rfl⟩
  have h₃ : {w | ∃ i, i < n ∧ w = tagWord Tag.dollar i ++ lift (cleanWord i)}.Finite := by
    apply ((Set.finite_Iic n).biUnion
      (fun i _ => Set.finite_singleton (tagWord Tag.dollar i ++ lift (cleanWord i)))).subset
    rintro w ⟨i, hi, rfl⟩
    exact Set.mem_biUnion (show i ∈ Set.Iic n from hi.le) rfl
  exact (h₁.union h₂).union h₃

theorem rightPrefix_succ_ne_nil (k : Nat) : rightPrefix (k + 1) ≠ [] := by
  simp [rightPrefix]

/-- `M♯_n` (`n = k+2 ≥ 2`) satisfies the capture condition of
lem:capture-left with the witness of lem:one-word for `M_n`. -/
theorem taggedLanguage_left_capture (k : Nat) :
    LeftCaptureCondition (taggedLanguage (k + 2)) (lift (rightPrefix (k + 1)))
      (lift (markedTail (k + 1))) (lift (cleanTail (k + 1))) := by
  apply tagged_left_capture _ (deletedLanguage (k + 2)) _ _ _ (rightmost_capture (k + 1))
    (rightPrefix_succ_ne_nil k)
  · intro w hw
    exact Or.inl (Or.inl hw)
  · exact taggedLanguage_ext (k + 2)

theorem lift_length (w : Word BracketedDoubling.Letter) : (lift w).length = w.length :=
  List.length_map _

/-- Theorem 6.10(b), product size: every kernel presentation of `M♯_n`,
`n ≥ 2`, has `ρ|N|max(κ,1) ≥ (3·2^n-n-5)/2`. -/
theorem tagged_kernel_lower_bound [Fintype N]
    (R : MixedRules N TLetter) (I : Set N) (K : N → Set (Word TLetter))
    (n : Nat) (hn : 2 ≤ n)
    (hL : grammarLanguage R I = taggedLanguage n)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (κ ρ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ) :
    3 * 2 ^ n - n - 5 ≤ 2 * (ρ * Fintype.card N * max κ 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hc : LeftCaptureCondition (grammarLanguage R I) (lift (rightPrefix (k + 1)))
      (lift (markedTail (k + 1))) (lift (cleanTail (k + 1))) := by
    rw [hL]
    exact taggedLanguage_left_capture k
  have hT : lift (markedTail (k + 1)) ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [lift_length, markedTail_length] at hl
    simp at hl
  have hf : (grammarLanguage R I).Finite := by
    rw [hL]
    exact taggedLanguage_finite _
  have h := left_capture_kernel_bound R I K hK _ _ _ hc hT κ ρ hκ hρ hf
  rw [lift_length, rightPrefix_length] at h
  simpa only [show k + 1 + 1 = k + 2 from rfl] using h

/-- Theorem 6.10(b) for typed kernel presentations under any observer. -/
theorem tagged_typed_kernel_lower_bound [Fintype N]
    (R : MixedRules N TLetter) (I : Set N) (K : N → Set (Word TLetter))
    (obs : Word TLetter → M) (τ : N → M)
    (hHom : ∀ A, K A ⊆ fiber obs (τ A))
    (hType : RuleFiberConsistent R obs τ)
    (n : Nat) (hn : 2 ≤ n)
    (hL : grammarLanguage R I = taggedLanguage n)
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A)))
    (κ ρ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ) :
    3 * 2 ^ n - n - 5 ≤ 2 * (ρ * Fintype.card N * max κ 1) :=
  tagged_kernel_lower_bound R I K n hn hL
    ((typed_kernel_spp_iff R I obs τ K hHom hType).mp hK) κ ρ hκ hρ

end KuriyamaMathlib.TaggedDoubling
