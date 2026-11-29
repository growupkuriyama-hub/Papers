import KuriyamaMathlib.Learning.Reconstruction
import KuriyamaMathlib.CFG.FreshStart

/-! Bridge the start-eliminated reconstruction to the manuscript's
full Rec_s, including the epsilon production when the sample contains
epsilon. The lower bound applies to the full reconstruction. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u z
variable {α : Type u} {M : Type z} [DecidableEq α]

def fullRecRules (D : Finset (Word α)) (obs : Word α → M) :
    MixedRules (Option (RecNT D)) α :=
  StartRules (RecRules D obs) (recInitial D) ([] ∈ D)

def fullRecLanguage (D : Finset (Word α)) (obs : Word α → M) : Set (Word α) :=
  grammarLanguage (fullRecRules D obs) {none}

theorem fullRec_old_yield (D : Finset (Word α)) (obs : Word α → M) (A : RecNT D) :
    LeastClosedLanguage (fullRecRules D obs) (some A) =
      LeastClosedLanguage (RecRules D obs) A :=
  start_old_yield _ _ _ A

theorem fullRec_language_eq (D : Finset (Word α)) (obs : Word α → M) :
    fullRecLanguage D obs =
      grammarLanguage (RecRules D obs) (recInitial D) ∪ {w | [] ∈ D ∧ w=[]} :=
  start_language _ _ _

theorem fullRec_language_no_epsilon (D : Finset (Word α)) (obs : Word α → M)
    (hD : [] ∉ D) :
    fullRecLanguage D obs = grammarLanguage (RecRules D obs) (recInitial D) :=
  start_language_no_epsilon _ _ _ hD

theorem fullRec_kernel_spp (D : Finset (Word α)) (obs : Word α → M)
    (L : Set (Word α)) (hD : (↑D : Set (Word α)) ⊆ L)
    (hSub : ObservationSubstitutable obs L) (hne : [] ∉ L)
    (hL : fullRecLanguage D obs=L) :
    grammarLanguage (RecRules D obs) (recInitial D)=L ∧
    SoundPrefixedPoint (RecRules D obs) (recInitial D) (fun A => closure L {A.val}) := by
  have hD' : [] ∉ D := fun h => hne (hD h)
  have he := (fullRec_language_no_epsilon D obs hD').symm.trans hL
  refine ⟨he,?_⟩
  have hs := rec_kernel_spp D obs L hD hSub he
  rw [he] at hs
  exact hs

/-- A characteristic sample must itself reconstruct the target, even
without using the condition for larger samples. -/
def RecCharacteristic (obs : Word α → M) (L : Set (Word α))
    (D : Finset (Word α)) : Prop :=
  (↑D : Set (Word α)) ⊆ L ∧
  ∀ E : Finset (Word α), D ⊆ E → (↑E : Set (Word α)) ⊆ L →
    fullRecLanguage E obs = L

namespace BracketedDoubling

theorem deletedLanguage_no_epsilon (n : Nat) : [] ∉ deletedLanguage n := by
  intro h
  obtain ⟨t,ht⟩ := h.1
  have hh := t.length_lower
  rw [ht] at hh
  simp at hh

theorem fullRec_data_lower_bound (D : Finset (Word Letter)) (obs : Word Letter → M)
    (n : Nat) (hn : 2 ≤ n)
    (hD : (↑D : Set (Word Letter)) ⊆ deletedLanguage n)
    (hSub : ObservationSubstitutable obs (deletedLanguage n))
    (hL : fullRecLanguage D obs=deletedLanguage n) :
    3*2^n-n-5 ≤ (sampleSize D)^3 := by
  have he := (fullRec_kernel_spp D obs _ hD hSub (deletedLanguage_no_epsilon n) hL).1
  exact rec_data_lower_bound D obs n hn hD hSub he

theorem rec_characteristic_lower_bound (D : Finset (Word Letter)) (obs : Word Letter → M)
    (n : Nat) (hn : 2 ≤ n)
    (hSub : ObservationSubstitutable obs (deletedLanguage n))
    (hChar : RecCharacteristic obs (deletedLanguage n) D) :
    3*2^n-n-5 ≤ (sampleSize D)^3 :=
  fullRec_data_lower_bound D obs n hn hChar.1 hSub (hChar.2 D (fun _ h => h) hChar.1)

end BracketedDoubling
end KuriyamaMathlib
