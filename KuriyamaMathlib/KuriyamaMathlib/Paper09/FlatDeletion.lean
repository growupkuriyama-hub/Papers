import KuriyamaMathlib.Paper09.TotalKernelLength
import KuriyamaMathlib.CFG.BoundedLists
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Flat deletion example, manuscript ex:flat(ii). Tags are explicit
flatPrefix words, and the deleted word is the untagged all-a payload. -/
namespace KuriyamaMathlib.FlatDeletion
open LeanCfgProject.TCS1
universe v
variable {N : Type v}

inductive Letter where
  | a | b | tag
  deriving DecidableEq, Fintype, Repr

def payload (i : Nat) : Set (Word Letter) :=
  {w | w.length = 2^i ∧ Letter.tag ∉ w}

def tagWord (i : Nat) : Word Letter :=
  [Letter.tag] ++ List.replicate i Letter.a ++ [Letter.tag]

def language (n : Nat) : Set (Word Letter) :=
  {w | w ∈ payload n ∨ ∃ i ≤ n, ∃ v ∈ payload i, w = tagWord i ++ v}

def flatPrefix (n : Nat) : Word Letter := List.replicate (2^n-1) Letter.a
def removed (n : Nat) : Word Letter := flatPrefix n ++ [Letter.a]
def deleted (n : Nat) : Set (Word Letter) := language n \ {removed n}

theorem payload_replace_last (i : Nat) (y : Word Letter)
    (h : y ++ [Letter.b] ∈ payload i) : y ++ [Letter.a] ∈ payload i := by
  change (y ++ [Letter.b]).length = 2^i ∧ Letter.tag ∉ y ++ [Letter.b] at h
  change (y ++ [Letter.a]).length = 2^i ∧ Letter.tag ∉ y ++ [Letter.a]
  simpa using h

private theorem split_last (p w y : Word Letter)
    (hne : w ≠ []) (h : p ++ w = y ++ [Letter.b]) :
    ∃ v, w = v ++ [Letter.b] ∧ y = p ++ v := by
  induction p generalizing y with
  | nil =>
    exact ⟨y,by simpa using h,by simp⟩
  | cons a p ih =>
    cases y with
    | nil =>
      have hl := congrArg List.length h
      have hw : 0 < w.length := List.length_pos_iff.mpr hne
      simp only [List.length_cons,List.length_append,List.nil_append,List.length_nil] at hl
      omega
    | cons c y =>
      have he : a = c ∧ p ++ w = y ++ [Letter.b] := List.cons.inj h
      obtain ⟨v,hv,hy⟩ := ih y he.2
      exact ⟨v,hv,by simp [he.1,hy]⟩

theorem language_replace_last (n : Nat) (y : Word Letter)
    (h : y ++ [Letter.b] ∈ language n) : y ++ [Letter.a] ∈ language n := by
  rcases h with h | ⟨i,hi,v,hv,he⟩
  · exact Or.inl (payload_replace_last n y h)
  · have hne : v ≠ [] := by
      intro hz
      have hp : 0 < (2:Nat)^i := pow_pos (by decide) _
      have hl := hv.1
      simp [hz] at hl
      omega
    obtain ⟨u,hu,hy⟩ := split_last (tagWord i) v y hne he.symm
    refine Or.inr ⟨i,hi,u ++ [Letter.a],?_,?_⟩
    · apply payload_replace_last i u
      rwa [← hu]
    · simp [hy,List.append_assoc]

theorem prefix_payload (n : Nat) (c : Letter) (hc : c ≠ Letter.tag) :
    flatPrefix n ++ [c] ∈ payload n := by
  have hp : 0 < (2:Nat)^n := pow_pos (by decide) _
  change (flatPrefix n ++ [c]).length = 2^n ∧ Letter.tag ∉ flatPrefix n ++ [c]
  constructor
  · simp only [flatPrefix,List.length_append,List.length_replicate,List.length_singleton]
    omega
  · simp [flatPrefix, hc, Ne.symm hc]

theorem deletion_capture (n : Nat) :
    CaptureCondition (deleted n) (flatPrefix n) [Letter.b] [Letter.a] := by
  have ha : flatPrefix n ++ [Letter.a] ∈ language n :=
    Or.inl (prefix_payload n Letter.a (by decide))
  have hb : flatPrefix n ++ [Letter.b] ∈ language n :=
    Or.inl (prefix_payload n Letter.b (by decide))
  exact (one_word_deletion_capture (language n) (flatPrefix n) [Letter.b] [Letter.a]
    ha hb (by decide) (language_replace_last n)).2

private theorem pow_two_mono (i n : Nat) (hi : i ≤ n) : (2:Nat)^i ≤ 2^n := by
  induction n with
  | zero =>
    have he : i=0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases h : i=n+1
    · rw [h]
    · have hh := ih (by omega)
      rw [pow_succ]
      omega

theorem language_finite (n : Nat) : (language n).Finite := by
  classical
  apply (boundedLists (n+2+2^n) : Finset (Word Letter)).finite_toSet.subset
  intro w hw
  apply (boundedLists_mem _ _).mpr
  rcases hw with h | ⟨i,hi,v,hv,rfl⟩
  · have hl := h.1
    omega
  · have hl := hv.1
    have hp := pow_two_mono i n hi
    simp only [tagWord,List.length_append,List.length_replicate,List.length_singleton]
    omega

theorem deleted_finite (n : Nat) : (deleted n).Finite :=
  (language_finite n).subset (fun _ h => h.1)

theorem flat_kernel_lower [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (K : N → Set (Word Letter))
    (n κ ρ : Nat) (hL : grammarLanguage R I = deleted n)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ) :
    2^n-1 ≤ ρ * Fintype.card N * max κ 1 := by
  have hc : CaptureCondition (grammarLanguage R I) (flatPrefix n) [Letter.b] [Letter.a] := by
    rw [hL]
    exact deletion_capture n
  have hf : (grammarLanguage R I).Finite := by rw [hL]; exact deleted_finite n
  simpa only [flatPrefix,List.length_replicate] using
    general_kernel_lower_bound R I K hK _ _ _ hc κ ρ hκ hρ hf

theorem flat_kernel_total_lower [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (K : N → Finset (Word Letter))
    (n : Nat) (hL : grammarLanguage R I = deleted n)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (↑(K A))))
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    4*(2^n-1) ≤ (productionLength P + kernelLength K)^2 := by
  letI : Nonempty Letter := ⟨Letter.a⟩
  have hc : CaptureCondition (grammarLanguage R I) (flatPrefix n) [Letter.b] [Letter.a] := by
    rw [hL]
    exact deletion_capture n
  have hf : (grammarLanguage R I).Finite := by rw [hL]; exact deleted_finite n
  simpa only [flatPrefix,List.length_replicate] using
    general_kernel_total_length R I K hK _ _ _ hc P hP hf

universe z
variable {M : Type z}

theorem flat_typed_kernel_lower [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (K : N → Set (Word Letter))
    (obs : Word Letter → M) (τ : N → M)
    (hTyped : RuleFiberConsistent R obs τ)
    (hHom : ∀ A, K A ⊆ fiber obs (τ A))
    (n κ ρ : Nat) (hL : grammarLanguage R I = deleted n)
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A)))
    (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ) :
    2^n-1 ≤ ρ * Fintype.card N * max κ 1 :=
  flat_kernel_lower R I K n κ ρ hL
    ((typed_kernel_spp_iff R I obs τ K hHom hTyped).mp hK) hκ hρ

theorem flat_typed_kernel_total_lower [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (K : N → Finset (Word Letter))
    (obs : Word Letter → M) (τ : N → M)
    (hTyped : RuleFiberConsistent R obs τ)
    (hHom : ∀ A, (↑(K A) : Set (Word Letter)) ⊆ fiber obs (τ A))
    (n : Nat) (hL : grammarLanguage R I = deleted n)
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (↑(K A)) obs (τ A)))
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    4*(2^n-1) ≤ (productionLength P + kernelLength K)^2 :=
  flat_kernel_total_lower R I K n hL
    ((typed_kernel_spp_iff R I obs τ (fun A => ↑(K A)) hHom hTyped).mp hK) P hP

theorem flat_real_root_of_squared (n total : Nat)
    (h : 4*(2^n-1) ≤ total^2) :
    2 * Real.sqrt ((2:ℝ)^n-1) ≤ (total:ℝ) := by
  have hp : 1 ≤ (2:Nat)^n := by
    have hpos : 0 < (2:Nat)^n := pow_pos (by decide) _
    omega
  have hreal : 4 * ((2:ℝ)^n-1) ≤ (total:ℝ)^2 := by
    have hc := (Nat.cast_le (α := ℝ)).mpr h
    push_cast [Nat.cast_sub hp] at hc
    exact hc
  have hpow : (1:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hp
  have hnon : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr hpow
  have hs : 0 ≤ Real.sqrt ((2:ℝ)^n-1) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt hnon
  have ht : (0:ℝ) ≤ (total:ℝ) := by positivity
  by_contra! hb
  have hpos : 0 < 2*Real.sqrt ((2:ℝ)^n-1) + (total:ℝ) := by linarith
  have hm := mul_pos (sub_pos.mpr hb) hpos
  nlinarith

theorem flat_kernel_total_real [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (K : N → Finset (Word Letter))
    (n : Nat) (hL : grammarLanguage R I = deleted n)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (↑(K A))))
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    2*Real.sqrt ((2:ℝ)^n-1) ≤ (↑(productionLength P + kernelLength K):ℝ) :=
  flat_real_root_of_squared n _ (flat_kernel_total_lower R I K n hL hK P hP)

theorem flat_typed_kernel_total_real [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (K : N → Finset (Word Letter))
    (obs : Word Letter → M) (τ : N → M)
    (hTyped : RuleFiberConsistent R obs τ)
    (hHom : ∀ A, (↑(K A) : Set (Word Letter)) ⊆ fiber obs (τ A))
    (n : Nat) (hL : grammarLanguage R I = deleted n)
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (↑(K A)) obs (τ A)))
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    2*Real.sqrt ((2:ℝ)^n-1) ≤ (↑(productionLength P + kernelLength K):ℝ) :=
  flat_real_root_of_squared n _
    (flat_typed_kernel_total_lower R I K obs τ hTyped hHom n hL hK P hP)

end KuriyamaMathlib.FlatDeletion
