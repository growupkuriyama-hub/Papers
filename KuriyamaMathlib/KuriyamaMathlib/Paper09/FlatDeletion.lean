import KuriyamaMathlib.Paper09.TotalKernelLength
import KuriyamaMathlib.CFG.BoundedLists

/-! Flat deletion example, manuscript ex:flat(ii). Tags are explicit
prefix words, and the deleted word is the untagged all-a payload. -/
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

def prefix (n : Nat) : Word Letter := List.replicate (2^n-1) Letter.a
def removed (n : Nat) : Word Letter := prefix n ++ [Letter.a]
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
      simp only [List.length_cons,List.length_append,List.nil_append,List.length_singleton] at hl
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
    prefix n ++ [c] ∈ payload n := by
  have hp : 0 < (2:Nat)^n := pow_pos (by decide) _
  change (prefix n ++ [c]).length = 2^n ∧ Letter.tag ∉ prefix n ++ [c]
  constructor
  · simp only [prefix,List.length_append,List.length_replicate,List.length_singleton]
    omega
  · simp [prefix, hc, Ne.symm hc]

theorem deletion_capture (n : Nat) :
    CaptureCondition (deleted n) (prefix n) [Letter.b] [Letter.a] := by
  have ha : prefix n ++ [Letter.a] ∈ language n :=
    Or.inl (prefix_payload n Letter.a (by decide))
  have hb : prefix n ++ [Letter.b] ∈ language n :=
    Or.inl (prefix_payload n Letter.b (by decide))
  exact (one_word_deletion_capture (language n) (prefix n) [Letter.b] [Letter.a]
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
  have hc : CaptureCondition (grammarLanguage R I) (prefix n) [Letter.b] [Letter.a] := by
    rw [hL]
    exact deletion_capture n
  have hf : (grammarLanguage R I).Finite := by rw [hL]; exact deleted_finite n
  simpa only [prefix,List.length_replicate] using
    general_kernel_lower_bound R I K hK _ _ _ hc κ ρ hκ hρ hf

theorem flat_kernel_total_lower [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (K : N → Finset (Word Letter))
    (n : Nat) (hL : grammarLanguage R I = deleted n)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (↑(K A))))
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    4*(2^n-1) ≤ (productionLength P + kernelLength K)^2 := by
  letI : Nonempty Letter := ⟨Letter.a⟩
  have hc : CaptureCondition (grammarLanguage R I) (prefix n) [Letter.b] [Letter.a] := by
    rw [hL]
    exact deletion_capture n
  have hf : (grammarLanguage R I).Finite := by rw [hL]; exact deleted_finite n
  simpa only [prefix,List.length_replicate] using
    general_kernel_total_length R I K hK _ _ _ hc P hP hf

end KuriyamaMathlib.FlatDeletion
