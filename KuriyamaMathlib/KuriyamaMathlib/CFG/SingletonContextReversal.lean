import KuriyamaMathlib.CFG.SingletonContextCompression

/-! Reversal transports prefix compression to suffix compression.
Reversal here is plain list reversal; no restriction on the alphabet
or on the grammar's productions is needed. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def reverseWordSet (L : Set (Word α)) : Set (Word α) :=
  {w | w.reverse ∈ L}

def reverseMixedRules (R : MixedRules N α) : MixedRules N α :=
  fun A rhs => R A rhs.reverse

theorem rhs_realizes_reverse (X : N → Set (Word α))
    (rhs : List (MixedSymbol N α)) (w : Word α)
    (h : RhsRealizes X rhs w) :
    RhsRealizes (fun A => reverseWordSet (X A)) rhs.reverse w.reverse := by
  induction rhs generalizing w with
  | nil =>
    have he : w=[] := h
    subst w
    rfl
  | cons s rhs ih =>
    cases s with
    | inr a =>
      obtain ⟨y,rfl,hy⟩ := h
      have hr := ih y hy
      have ha : RhsRealizes (fun A => reverseWordSet (X A)) [Sum.inr a] [a] :=
        ⟨[],rfl,rfl⟩
      simpa only [List.reverse_cons] using rhs_realizes_append _ rhs.reverse
        [Sum.inr a] y.reverse [a] hr ha
    | inl A =>
      obtain ⟨x,y,rfl,hx,hy⟩ := h
      have hr := ih y hy
      have hx' : x.reverse∈reverseWordSet (X A) := by
        change x.reverse.reverse∈X A
        simpa using hx
      have ha : RhsRealizes (fun A => reverseWordSet (X A)) [Sum.inl A] x.reverse :=
        ⟨x.reverse,[],by simp,hx',rfl⟩
      simpa only [List.reverse_cons,List.reverse_append] using rhs_realizes_append _
        rhs.reverse [Sum.inl A] y.reverse x.reverse hr ha

theorem reverseWordSet_involutive (L : Set (Word α)) :
    reverseWordSet (reverseWordSet L)=L := by
  ext w
  change w.reverse.reverse∈L ↔ w∈L
  simp

theorem reverseMixedRules_involutive (R : MixedRules N α) :
    reverseMixedRules (reverseMixedRules R)=R := by
  funext A rhs
  simp [reverseMixedRules]

theorem reverse_grammarClosed (R : MixedRules N α) (X : N → Set (Word α))
    (h : GrammarClosed R X) :
    GrammarClosed (reverseMixedRules R) (fun A => reverseWordSet (X A)) := by
  intro A w hw
  obtain ⟨rhs,hr,hd⟩ := hw
  change w.reverse∈X A
  apply h A
  refine ⟨rhs.reverse,hr,?_⟩
  have hv := rhs_realizes_reverse _ rhs w hd
  simpa only [reverseWordSet_involutive] using hv

theorem reverse_leastClosed (R : MixedRules N α) (A : N) :
    LeastClosedLanguage (reverseMixedRules R) A =
      reverseWordSet (LeastClosedLanguage R A) := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (reverse_grammarClosed R _ (leastClosed_closed R)) A
  · intro w hw
    change w.reverse ∈ LeastClosedLanguage R A at hw
    have h := leastClosed_subset R
      (show GrammarClosed R (fun B => reverseWordSet (LeastClosedLanguage (reverseMixedRules R) B)) from by
        have he := reverse_grammarClosed (reverseMixedRules R) _ (leastClosed_closed (reverseMixedRules R))
        rw [reverseMixedRules_involutive] at he
        exact he) A hw
    change w.reverse.reverse∈LeastClosedLanguage (reverseMixedRules R) A at h
    simpa using h

theorem reverse_grammarLanguage (R : MixedRules N α) (I : Set N) :
    grammarLanguage (reverseMixedRules R) I = reverseWordSet (grammarLanguage R I) := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    rw [reverse_leastClosed] at hw
    exact ⟨A,hA,hw⟩
  · rintro ⟨A,hA,hw⟩
    refine ⟨A,hA,?_⟩
    rw [reverse_leastClosed]
    exact hw

theorem reverse_singleton_closure (L : Set (Word α)) (x : Word α) :
    closure (reverseWordSet L) {x.reverse}=reverseWordSet (closure L {x}) := by
  ext w
  constructor
  · intro hw
    change w.reverse∈closure L {x}
    intro c hc
    have hd : (c.2.reverse,c.1.reverse)∈frames (reverseWordSet L) {x.reverse} := by
      intro y hy
      have he : y=x.reverse := hy
      subst y
      change (c.2.reverse++x.reverse++c.1.reverse).reverse∈L
      simpa [List.reverse_append,List.append_assoc] using hc x (by simp)
    have hh := hw _ hd
    change (c.2.reverse++w++c.1.reverse).reverse∈L at hh
    simpa [List.reverse_append,List.append_assoc] using hh
  · intro hw c hc
    change w.reverse∈closure L {x} at hw
    have hd : (c.2.reverse,c.1.reverse)∈frames L {x} := by
      intro y hy
      have he : y=x := hy
      subst y
      have hh := hc x.reverse (by simp)
      change (c.1++x.reverse++c.2).reverse∈L at hh
      simpa [List.reverse_append,List.append_assoc] using hh
    have hh := hw _ hd
    change (c.1++w++c.2).reverse∈L
    simpa [List.reverse_append,List.append_assoc] using hh

theorem reverse_singleton_spp (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (h : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A})) :
    SoundPrefixedPoint (reverseMixedRules R) I
      (fun A => closure (grammarLanguage (reverseMixedRules R) I) {(K A).reverse}) := by
  have he : (fun A => closure (grammarLanguage (reverseMixedRules R) I) {(K A).reverse}) =
      (fun A => reverseWordSet (closure (grammarLanguage R I) {K A})) := by
    funext A
    rw [reverse_grammarLanguage,reverse_singleton_closure]
  rw [he]
  apply (spp_iff _ _ _).mpr
  refine ⟨reverse_grammarClosed R _ h.1,?_⟩
  intro A hA w hw
  rw [reverse_grammarLanguage]
  exact ((spp_iff R I _).mp h).2 A hA hw

theorem singleton_suffix_compression [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A}))
    (κ ρ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (a b : Word α)
    (hw : a++b∈grammarLanguage R I) :
    ∃ b', a++b'∈grammarLanguage R I ∧
      ContextExpands (grammarLanguage R I) b' b ∧
      b'.length≤ρ*Fintype.card N*max κ 1 := by
  have hf' : (grammarLanguage (reverseMixedRules R) I).Finite := by
    rw [reverse_grammarLanguage]
    exact hf.preimage (show Function.Injective (List.reverse : Word α → Word α) from
      fun x y h => by simpa using congrArg List.reverse h).injOn
  have hr : ∀ A rhs, reverseMixedRules R A rhs → rhs.length≤ρ := by
    intro A rhs h
    simpa using hρ A rhs.reverse h
  have hw' : b.reverse++a.reverse∈grammarLanguage (reverseMixedRules R) I := by
    rw [reverse_grammarLanguage]
    change (b.reverse++a.reverse).reverse∈grammarLanguage R I
    simpa [List.reverse_append] using hw
  obtain ⟨v,hv,hex,hlen⟩ := singleton_prefix_compression (reverseMixedRules R) I
    (fun A => (K A).reverse) (reverse_singleton_spp R I K hK) κ ρ
    (fun A => by simpa using hκ A) hr hf' b.reverse a.reverse hw'
  rw [reverse_grammarLanguage] at hv
  refine ⟨v.reverse,?_,?_,by simpa using hlen⟩
  · change (v++a.reverse).reverse∈grammarLanguage R I at hv
    simpa [List.reverse_append] using hv
  · intro p q h
    have hh : q.reverse++v++p.reverse∈grammarLanguage (reverseMixedRules R) I := by
      rw [reverse_grammarLanguage]
      change (q.reverse++v++p.reverse).reverse∈grammarLanguage R I
      simpa [List.reverse_append,List.append_assoc] using h
    have hh' := hex q.reverse p.reverse hh
    rw [reverse_grammarLanguage] at hh'
    change (q.reverse++b.reverse++p.reverse).reverse∈grammarLanguage R I at hh'
    simpa [List.reverse_append,List.append_assoc] using hh'

end KuriyamaMathlib
