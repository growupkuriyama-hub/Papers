import KuriyamaMathlib.CFG.SingletonContextReversal

/-! Paper 09 prop:one-kernel, both sides. The same bounded frame
sets represent singleton closures even for words that never occur
in the target. Typed presentations use the existing kernel reduction. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

def boundedSingletonFrames (L : Set (Word α)) (t : Word α) (B : Nat) :
    Set (Context α) :=
  {c | c.1++t++c.2∈L ∧ c.1.length+c.2.length≤B}

theorem singleton_short_separator [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A}))
    (κ ρ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (p q t x : Word α)
    (ht : p++t++q∈grammarLanguage R I)
    (hx : p++x++q∉grammarLanguage R I) :
    ∃ c∈boundedSingletonFrames (grammarLanguage R I) t (2*(ρ*Fintype.card N*max κ 1)),
      c.1++x++c.2∉grammarLanguage R I := by
  obtain ⟨p',hp',hbad,hplen⟩ := singleton_prefix_separator R I K hK κ ρ hκ hρ hf p q t x ht hx
  obtain ⟨q',hq',hex,hqlen⟩ := singleton_suffix_compression R I K hK κ ρ hκ hρ hf (p'++t) q hp'
  refine ⟨(p',q'),⟨hq',?_⟩,?_⟩
  · change p'.length + q'.length ≤ 2 * (ρ * Fintype.card N * max κ 1)
    omega
  · intro h
    apply hbad
    have hh := hex (p'++x) [] (by simpa using h)
    simpa using hh

theorem singleton_short_frames_eq [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A}))
    (κ ρ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (t : Word α) :
    exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) t (2*(ρ*Fintype.card N*max κ 1))) =
      closure (grammarLanguage R I) {t} := by
  classical
  apply Set.Subset.antisymm
  · intro x hx c hc
    by_contra hbad
    obtain ⟨d,hd,hn⟩ := singleton_short_separator R I K hK κ ρ hκ hρ hf
      c.1 c.2 t x (hc t (by simp)) hbad
    exact hn (hx d hd)
  · intro x hx c hc
    apply hx c
    intro w hw
    have he : w=t := hw
    subst w
    exact hc.1

/-- Finiteness follows even without assuming a finite alphabet: every
context of a fixed word is determined by an accepted word and a cut. -/
theorem boundedSingletonFrames_finite (L : Set (Word α)) (hf : L.Finite)
    (t : Word α) (B : Nat) : (boundedSingletonFrames L t B).Finite := by
  let S : Set (Word α × Nat) := L ×ˢ Set.Iic B
  have hS : S.Finite := hf.prod (Set.finite_Iic B)
  let f : Word α × Nat → Context α :=
    fun wi => (wi.1.take wi.2,wi.1.drop (wi.2+t.length))
  apply (hS.image f).subset
  intro c hc
  refine ⟨(c.1++t++c.2,c.1.length),⟨hc.1,?_⟩,?_⟩
  · change c.1.length≤B
    have h := hc.2
    omega
  · rcases c with ⟨p,q⟩
    change ((p++t++q).take p.length,(p++t++q).drop (p.length+t.length))=(p,q)
    apply Prod.ext
    · simp [List.append_assoc]
    · rw [← List.length_append]
      simp

theorem singleton_short_frame_spp [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A}))
    (κ ρ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) :
    SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) (K A) (2*(ρ*Fintype.card N*max κ 1)))) := by
  have he : (fun A => exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) (K A) (2*(ρ*Fintype.card N*max κ 1)))) =
      (fun A => closure (grammarLanguage R I) {K A}) := by
    funext A
    exact singleton_short_frames_eq R I K hK κ ρ hκ hρ hf (K A)
  rw [he]
  exact hK

theorem singleton_short_typed_frame_spp [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (obs : Word α → M) (τ : N → M)
    (hHom : ∀ A, ({K A} : Set (Word α))⊆fiber obs (τ A))
    (hType : RuleFiberConsistent R obs τ)
    (hK : SoundPrefixedPoint R I (fun A => typedClosure (grammarLanguage R I) {K A} obs (τ A)))
    (κ ρ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) :
    SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) (K A) (2*(ρ*Fintype.card N*max κ 1))) ∩ fiber obs (τ A)) := by
  have hu := (typed_kernel_spp_iff R I obs τ (fun A => {K A}) hHom hType).mp hK
  have he : (fun A => exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) (K A) (2*(ρ*Fintype.card N*max κ 1))) ∩ fiber obs (τ A)) =
      (fun A => typedClosure (grammarLanguage R I) {K A} obs (τ A)) := by
    funext A
    unfold typedClosure
    rw [singleton_short_frames_eq R I K hu κ ρ hκ hρ hf (K A)]
  rw [he]
  exact hK

theorem singleton_frame_parameter_bound (a κ ell : Nat)
    (h : ell ≤ 2 * (a * max κ 1)) :
    a * max ell 1 ≤ 2 * (a * max κ 1)^2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hm : 1 ≤ max κ 1 := Nat.le_max_right _ _
    have ha' : a ≤ a * max κ 1 := by
      simpa using Nat.mul_le_mul_left a hm
    have hp : 0 < a := Nat.pos_of_ne_zero ha
    have hpos : 1 ≤ 2 * (a * max κ 1) := by omega
    have hb : max ell 1 ≤ 2 * (a * max κ 1) := max_le h hpos
    calc
      _ ≤ (a * max κ 1) * (2 * (a * max κ 1)) := Nat.mul_le_mul ha' hb
      _ = _ := by ring

end KuriyamaMathlib
