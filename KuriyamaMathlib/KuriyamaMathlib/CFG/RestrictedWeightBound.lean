import KuriyamaMathlib.CFG.WeightedOgden

/-! A weight invariant on a restricted part of a category bounds
its weight by the ordinary marked pumping threshold. The allowed
alphabet restriction is essential: a category may also have other
yields which are irrelevant to the invariant. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem weight_bound_of_restricted_invariant [Fintype N]
    (R : MixedRules N α) (A : N)
    (ρ : Nat) (hρ : ∀ B rhs, R B rhs → rhs.length ≤ ρ)
    (weight : α → Nat) (hweight : ∀ a, weight a ≤ 1)
    (allowed : α → Prop) (b : Nat)
    (hinv : ∀ w∈LeastClosedLanguage R A,
      (∀ a∈w, allowed a) → wordWeight weight w=b)
    (w : Word α) (hw : w∈LeastClosedLanguage R A)
    (ha : ∀ a∈w, allowed a) :
    wordWeight weight w≤(max ρ 1)^(Fintype.card N) := by
  by_contra hn
  have hlang : w∈grammarLanguage R {A} := ⟨A,by simp,hw⟩
  obtain ⟨B,p,q,l,r,y,he,hpos,_,_,_,_,hp⟩ :=
    (weighted_ogden R {A} weight hweight ρ hρ w hlang (by omega)).pumped
  have hw0 : p++y++q∈LeastClosedLanguage R A := by
    obtain ⟨C,hC,hCw⟩ := hp 0
    have hCA : C=A := Set.mem_singleton_iff.mp hC
    subst C
    simpa only [pumpWord] using hCw
  have ha0 : ∀ a∈p++y++q, allowed a := by
    intro a hm
    apply ha a
    rw [he]
    simp only [List.mem_append] at hm ⊢
    tauto
  have h1 := hinv w hw ha
  have h0 := hinv _ hw0 ha0
  rw [he] at h1
  simp only [wordWeight_append] at h1 h0
  omega

/-- A uniform bound on every nonterminal yield in one RHS
realization gives a linear bound on its total weight. -/
theorem rhs_weight_bound (R : MixedRules N α) (weight : α → Nat)
    (hweight : ∀ a, weight a ≤ 1) (B : Nat) (hB : 1 ≤ B)
    (rhs : List (MixedSymbol N α)) (w : Word α)
    (hw : RhsRealizes (LeastClosedLanguage R) rhs w)
    (hchild : ∀ A, Sum.inl A ∈ rhs →
      ∀ x∈LeastClosedLanguage R A, (∀ a∈x, a∈w) → wordWeight weight x≤B) :
    wordWeight weight w≤rhs.length*B := by
  induction rhs generalizing w with
  | nil =>
    have he : w=[] := hw
    subst w
    simp
  | cons s rhs ih =>
    cases s with
    | inr a =>
      obtain ⟨v,rfl,hv⟩ := hw
      have hb := ih v hv (fun A hA x hx hsub =>
        hchild A (List.mem_cons_of_mem _ hA) x hx
          (fun t ht => List.mem_cons_of_mem _ (hsub t ht)))
      have ha := hweight a
      simp only [wordWeight_cons,List.length_cons,Nat.succ_mul]
      omega
    | inl A =>
      obtain ⟨x,y,rfl,hx,hy⟩ := hw
      have hb := hchild A (by simp) x hx
        (fun t ht => List.mem_append.mpr (Or.inl ht))
      have hc := ih y hy (fun C hC z hz hsub =>
        hchild C (List.mem_cons_of_mem _ hC) z hz
          (fun t ht => List.mem_append.mpr (Or.inr (hsub t ht))))
      simp only [wordWeight_append,List.length_cons,Nat.succ_mul]
      omega

end KuriyamaMathlib
