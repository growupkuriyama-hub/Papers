import KuriyamaMathlib.Learning.SampleFactors
import KuriyamaMathlib.Paper02CFG
import KuriyamaMathlib.Paper09.DeletionLowerBound

/-! The start-eliminated Rec_s grammar of Paper 09 lem:rec-kernel,
for nonempty samples without epsilon. This uses the current observation
interface, not the older fixed monoid reconstruction executable. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u z
variable {α : Type u} {M : Type z} [DecidableEq α]

abbrev RecNT (D : Finset (Word α)) := {x // x ∈ sampleFactors D}

inductive RecRules (D : Finset (Word α)) (obs : Word α → M) :
    MixedRules (RecNT D) α
  | binary (A B C : RecNT D) (h : A.val=B.val++C.val) :
      RecRules D obs A [Sum.inl B,Sum.inl C]
  | unary (A B : RecNT D) (ht : obs A.val=obs B.val)
      (hs : HaveSharedContext (↑D : Set (Word α)) A.val B.val) :
      RecRules D obs A [Sum.inl B]
  | literal (A : RecNT D) (a : α) (h : A.val=[a]) :
      RecRules D obs A [Sum.inr a]

def recInitial (D : Finset (Word α)) : Set (RecNT D) :=
  {A | A.val ∈ D}

theorem recRules_rhs_bound (D : Finset (Word α)) (obs : Word α → M)
    (A : RecNT D) (rhs : List (MixedSymbol (RecNT D) α))
    (hr : RecRules D obs A rhs) : rhs.length ≤ 2 := by
  cases hr <;> simp

theorem singleton_frames_eq_distribution (L : Set (Word α)) (x : Word α) :
    frames L {x} = Distribution L x := by
  ext c
  constructor
  · intro h
    exact h x (by simp)
  · intro h y hy
    have he : y=x := hy
    subst y
    exact h

theorem rec_closure_closed (D : Finset (Word α)) (obs : Word α → M)
    (L : Set (Word α)) (hD : (↑D : Set (Word α)) ⊆ L)
    (hSub : ObservationSubstitutable obs L) :
    GrammarClosed (RecRules D obs) (fun A => closure L {A.val}) := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  cases hr with
  | binary A B C he =>
    obtain ⟨x,y,hxy,hx,y',t,hy,hy',ht⟩ := hw
    have ht' : t=[] := ht
    subst t
    have hyy : y=y' := by simpa using hy
    subst y
    have hprod : w ∈ wordProduct (closure L {B.val}) (closure L {C.val}) :=
      ⟨x,hx,y',hy',by simpa only [List.append_nil] using hxy⟩
    have hh := closure_product_subset L {B.val} {C.val} hprod
    have hset : wordProduct ({B.val} : Set (Word α)) {C.val} ⊆ {A.val} := by
      rintro z ⟨u,hu,v,hv,rfl⟩
      have hu' : u=B.val := hu
      have hv' : v=C.val := hv
      rw [hu',hv',← he]
      exact rfl
    exact closure_mono L hset hh
  | unary A B ht hs =>
    obtain ⟨x,y,he,hx,hy⟩ := hw
    have hy' : y=[] := hy
    subst y
    have hwx : w=x := by simpa using he
    subst w
    have hA := ((sampleFactors_spec D A.val).mp A.property).1
    have hB := ((sampleFactors_spec D B.val).mp B.property).1
    obtain ⟨p,q,hp,hq⟩ := hs
    have hDist := hSub A.val B.val hA hB ht ⟨p,q,hD hp,hD hq⟩
    have hf : frames L {A.val} = frames L {B.val} := by
      rw [singleton_frames_eq_distribution,singleton_frames_eq_distribution,hDist]
    simp only [List.append_nil]
    change x ∈ exemplars L (frames L {A.val})
    rw [hf]
    exact hx
  | literal A a he =>
    obtain ⟨t,hw,ht⟩ := hw
    have ht' : t=[] := ht
    subst t
    have hwa : w=[a] := hw
    rw [hwa,← he]
    exact subset_closure L {A.val} rfl

theorem rec_kernel_spp (D : Finset (Word α)) (obs : Word α → M)
    (L : Set (Word α)) (hD : (↑D : Set (Word α)) ⊆ L)
    (hSub : ObservationSubstitutable obs L)
    (hL : grammarLanguage (RecRules D obs) (recInitial D)=L) :
    SoundPrefixedPoint (RecRules D obs) (recInitial D)
      (fun A => closure (grammarLanguage (RecRules D obs) (recInitial D)) {A.val}) := by
  apply (spp_iff _ _ _).mpr
  rw [hL]
  refine ⟨rec_closure_closed D obs L hD hSub,?_⟩
  intro A hA
  exact closure_singleton_subset_language L A.val (hD hA)

theorem rec_nt_bound (D : Finset (Word α)) :
    2*Fintype.card (RecNT D) ≤ (sampleSize D)^2 := by
  change 2*Fintype.card {x // x ∈ sampleFactors D} ≤ _
  rw [Fintype.card_coe]
  exact sampleFactors_card D

namespace BracketedDoubling

theorem rec_data_lower_bound (D : Finset (Word Letter)) (obs : Word Letter → M)
    (n : Nat) (hn : 2 ≤ n)
    (hD : (↑D : Set (Word Letter)) ⊆ deletedLanguage n)
    (hSub : ObservationSubstitutable obs (deletedLanguage n))
    (hL : grammarLanguage (RecRules D obs) (recInitial D)=deletedLanguage n) :
    3*2^n-n-5 ≤ (sampleSize D)^3 := by
  have hS : 1 ≤ sampleSize D := by
    have hw := (rightmost_capture (n-1) (rightPrefix (n-1))).mpr rfl
    have hnn : n-1+1=n := by omega
    have hm : rightPrefix (n-1)++markedTail (n-1) ∈
        grammarLanguage (RecRules D obs) (recInitial D) := by
      rw [hL]
      simpa only [hnn] using hw.1
    obtain ⟨A,hA,_⟩ := hm
    have h := sample_word_charge D A.val hA
    omega
  have h := deleted_kernel_lower_bound (RecRules D obs) (recInitial D)
    (fun A => {A.val}) n hn hL (rec_kernel_spp D obs _ hD hSub hL)
    2 (sampleSize D) (recRules_rhs_bound D obs) (by
      intro A w hw
      have he : w=A.val := hw
      rw [he]
      exact sampleFactor_length D A.val A.property)
  rw [max_eq_left hS] at h
  have hcard := rec_nt_bound D
  have hb := Nat.mul_le_mul_right (sampleSize D) hcard
  exact h.trans (by simpa [pow_succ] using hb)

end BracketedDoubling
end KuriyamaMathlib
