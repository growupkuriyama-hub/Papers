import KuriyamaMathlib.CFG.GeneralKernelLowerBound
import KuriyamaMathlib.CFG.KernelAugmentation

/-! Paper 09 prop:one-kernel: semantic replacement and the first
boundary-compression layer. A compressed word is allowed in its
category, and every context accepting it accepts the original word.
The latter direction preserves counterexamples after shortening. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def ContextExpands (L : Set (Word α)) (short original : Word α) : Prop :=
  ∀ p q, p++short++q∈L → p++original++q∈L

theorem contextExpands_iff (L : Set (Word α)) (short original : Word α) :
    ContextExpands L short original ↔ original∈closure L {short} := by
  constructor
  · intro h c hc
    exact h c.1 c.2 (hc short (by simp))
  · intro h p q hp
    apply h (p,q)
    intro w hw
    have he : w=short := hw
    simpa [he] using hp

theorem ContextExpands.refl (L : Set (Word α)) (w : Word α) :
    ContextExpands L w w := fun _ _ h => h

theorem ContextExpands.trans {L : Set (Word α)} {a b c : Word α}
    (hab : ContextExpands L a b) (hbc : ContextExpands L b c) :
    ContextExpands L a c := fun p q h => hbc p q (hab p q h)

theorem ContextExpands.append {L : Set (Word α)} {a b x y : Word α}
    (h₁ : ContextExpands L a b) (h₂ : ContextExpands L x y) :
    ContextExpands L (a++x) (b++y) := by
  intro p q h
  have ha := h₁ p (x++q) (by simpa only [List.append_assoc] using h)
  have hb := h₂ (p++b) q (by simpa only [List.append_assoc] using ha)
  simpa only [List.append_assoc] using hb

/-- Replace each complete child yield by its singleton kernel, leaving
terminal symbols unchanged. No pumping assumption is used here. -/
theorem compress_rhs_singleton (R : MixedRules N α) (I : Set N)
    (K : N → Word α)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A}))
    (κ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (rhs : List (MixedSymbol N α)) (w : Word α)
    (hw : RhsRealizes (LeastClosedLanguage R) rhs w) :
    ∃ w', RhsRealizes (fun A => closure (grammarLanguage R I) {K A}) rhs w' ∧
      ContextExpands (grammarLanguage R I) w' w ∧ w'.length≤rhs.length*max κ 1 := by
  induction rhs generalizing w with
  | nil =>
    have he : w=[] := hw
    subst w
    exact ⟨[],rfl,ContextExpands.refl _ _,by simp⟩
  | cons s rhs ih =>
    cases s with
    | inr a =>
      obtain ⟨y,rfl,hy⟩ := hw
      obtain ⟨y',hy',he,hlen⟩ := ih y hy
      refine ⟨a::y',⟨y',rfl,hy'⟩,?_,?_⟩
      · exact (ContextExpands.refl _ [a]).append he
      · have hh := Nat.le_max_right κ 1
        simp only [List.length_cons,Nat.succ_mul]
        omega
    | inl A =>
      obtain ⟨x,y,rfl,hx,hy⟩ := hw
      obtain ⟨y',hy',he,hlen⟩ := ih y hy
      have hx' := leastClosed_subset R hK.1 A hx
      have hsub := (contextExpands_iff _ (K A) x).mpr hx'
      refine ⟨K A++y',⟨K A,y',rfl,subset_closure _ _ (by simp),hy'⟩,
        hsub.append he,?_⟩
      have hh := (hκ A).trans (Nat.le_max_left κ 1)
      simp only [List.length_append,List.length_cons,Nat.succ_mul]
      omega

theorem cut_append_middle_weak {a b l x r : Word α}
    (h : a++b=l++x++r) (hle : l.length≤a.length)
    (hbound : a.length≤l.length+x.length) :
    ∃ u v : Word α, a=l++u ∧ x=u++v ∧ b=v++r := by
  obtain ⟨u,hu,hv⟩ := append_prefix_compare
    (show a++b=l++(x++r) by simpa only [List.append_assoc] using h) hle
  have hl : u.length≤x.length := by
    rw [hu,List.length_append] at hbound
    omega
  obtain ⟨v,hx,hb⟩ := append_prefix_compare hv hl
  exact ⟨u,v,hu,hx,hb⟩

/-- An accepted prefix can be compressed while retaining its final
terminal boundary. All ancestor bookkeeping refers to the original
minimum derivation, not to the compressed word. -/
theorem compress_prefix_spine [Fintype N] [DecidableEq N]
    (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A}))
    (κ ρ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (root : N) (hroot : root∈I) :
    ∀ (fuel : Nat) (A : N) (p q a b : Word α) (c k : Nat) (visited : Finset N),
      visited.card+fuel=Fintype.card N →
      CostContext R root A p q c →
      AncestorHistory R root A p q c visited →
      NodeCost R A (a++b) k →
      (∀ j, NodeCost R root (p++(a++b)++q) j → c+k≤j) →
      ∃ a', a'++b∈closure (grammarLanguage R I) {K A} ∧
        ContextExpands (grammarLanguage R I) a' a ∧ a'.length≤ρ*fuel*max κ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro A p q a b c k visited hcard outer hist bottom hmin
    have hnot := current_not_in_history R I root A hroot p q (a++b) c k
      visited hist bottom hf hmin
    have hcount : (insert A visited).card≤Fintype.card N := by
      simpa using Finset.card_le_card (Finset.subset_univ (insert A visited))
    have hi : (insert A visited).card=visited.card+1 := by simp [hnot]
    omega
  | succ fuel ih =>
    intro A p q a b c k visited hcard outer hist bottom hmin
    by_cases ha0 : a=[]
    · subst a
      refine ⟨[],?_,ContextExpands.refl _ _,by simp⟩
      exact leastClosed_subset R hK.1 A (nodeCost_mem R bottom)
    have hnot := current_not_in_history R I root A hroot p q (a++b) c k
      visited hist bottom hf hmin
    obtain ⟨rhs,hr,dd⟩ := bottom
    have hpos : 0<a.length := List.length_pos_iff.mpr ha0
    have hj : a.length-1<(a++b).length := by simp only [List.length_append]; omega
    obtain ⟨pre,s,post,l,x,r,nL,nX,nR,hrhs,hw,hk,hle,hlt,dl,dx,dr⟩ :=
      costDerives_locate R dd (a.length-1) hj
    have hle' : l.length≤a.length := by omega
    have hbound : a.length≤l.length+x.length := by omega
    obtain ⟨u,v,ha,hx,hbr⟩ := cut_append_middle_weak hw hle' hbound
    have hr' : R A (pre++s::post) := hrhs ▸ hr
    have hpre : pre.length+1≤ρ := by
      have hh := hρ A _ hr'
      simp only [List.length_append,List.length_cons] at hh
      omega
    obtain ⟨l',hl',hlex,hlen⟩ := compress_rhs_singleton R I K hK κ hκ pre l
      (costDerives_realizes R _ (leastClosed_closed R) dl)
    have hv : b=v++r := hbr
    have hpost := rhsRealizes_mono (leastClosed_subset R hK.1)
      (costDerives_realizes R _ (leastClosed_closed R) dr)
    have hnext : ∃ u', RhsRealizes (fun B => closure (grammarLanguage R I) {K B}) [s] (u'++v) ∧
        ContextExpands (grammarLanguage R I) u' u ∧
        u'.length≤(ρ*fuel+1)*max κ 1 := by
      cases s with
      | inr letter =>
        obtain ⟨he,_⟩ := costDerives_one_terminal R letter x nX dx
        refine ⟨u,?_,ContextExpands.refl _ _,?_⟩
        · rw [← hx,he]
          exact ⟨[],rfl,rfl⟩
        · have hh := congrArg List.length (hx.symm.trans he)
          have hh' : u.length≤1 := by simp only [List.length_append,List.length_singleton] at hh; omega
          exact hh'.trans (by
            have hh1 := Nat.le_max_right κ 1
            simpa [Nat.add_mul] using (show 1≤ρ*fuel*max κ 1+max κ 1 by omega))
      | inl C =>
        obtain ⟨k',dChild,hnX⟩ := costDerives_one_nonterminal R C x nX dx
        have hChild : NodeCost R C (u++v) k' := by simpa only [hx] using dChild
        have hi : (insert A visited).card = visited.card + 1 := by simp [hnot]
        have hcard' : (insert A visited).card+fuel=Fintype.card N := by omega
        obtain ⟨u',hcat,hex,hlen'⟩ := ih C (p++l) (r++q) u v
          (c+nL+nR+1) k' (insert A visited) hcard'
          (CostContext.child outer hr' dl dr)
          (ancestorHistory_child R root A C p q l r c nL nR pre post visited outer hist hr' dl dr)
          hChild (by
            intro j hj'
            have hh : (p++l)++(u++v)++(r++q)=p++(a++b)++q := by
              rw [ha,hv]; simp only [List.append_assoc]
            have hm := hmin j (by simpa only [hh] using hj')
            omega)
        refine ⟨u',⟨u'++v,[],by simp,hcat,rfl⟩,hex,?_⟩
        exact hlen'.trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨u',hcat,hex,hlen'⟩ := hnext
    refine ⟨l'++u',?_,by rw [ha]; exact hlex.append hex,?_⟩
    · apply hK.1 A
      refine ⟨pre++s::post,hr',?_⟩
      have hmid := rhs_realizes_append _ [s] post (u'++v) r hcat hpost
      have hall := rhs_realizes_append _ pre (s::post) l' ((u'++v)++r) hl' (by simpa using hmid)
      simpa only [hv,List.append_assoc] using hall
    · simp only [List.length_append,Nat.mul_succ,Nat.add_mul] at *
      have hle := Nat.mul_le_mul_right (max κ 1) hpre
      simp only [Nat.add_mul,one_mul] at hle
      omega


theorem singleton_prefix_compression [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A}))
    (κ ρ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (a b : Word α)
    (hw : a++b∈grammarLanguage R I) :
    ∃ a', a'++b∈grammarLanguage R I ∧
      ContextExpands (grammarLanguage R I) a' a ∧
      a'.length≤ρ*Fintype.card N*max κ 1 := by
  classical
  obtain ⟨root,hroot,hgen⟩ := hw
  obtain ⟨k,hd,hmin⟩ := minimum_node_cost R root (a++b) hgen
  obtain ⟨a',ha',hex,hlen⟩ := compress_prefix_spine R I K hK κ ρ hκ hρ hf root hroot
    (Fintype.card N) root [] [] a b 0 k ∅ (by simp) CostContext.root
    (ancestorHistory_empty R root) hd (by
      intro j hj
      have hj' : NodeCost R root (a++b) j := by
        simpa only [List.nil_append,List.append_nil] using hj
      simpa only [Nat.zero_add] using hmin j hj')
  exact ⟨a',((spp_iff R I _).mp hK).2 root hroot ha',hex,hlen⟩

/-- One-sided shortening already preserves a separating context. -/
theorem singleton_prefix_separator [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A}))
    (κ ρ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (p q t x : Word α)
    (ht : p++t++q∈grammarLanguage R I)
    (hx : p++x++q∉grammarLanguage R I) :
    ∃ p', p'++t++q∈grammarLanguage R I ∧
      p'++x++q∉grammarLanguage R I ∧
      p'.length≤ρ*Fintype.card N*max κ 1 := by
  obtain ⟨p',hp',he,hlen⟩ := singleton_prefix_compression R I K hK κ ρ hκ hρ hf
    p (t++q) (by simpa only [List.append_assoc] using ht)
  refine ⟨p',by simpa only [List.append_assoc] using hp',?_,hlen⟩
  intro h
  apply hx
  have hh := he [] (x++q) (by simpa [List.append_assoc] using h)
  simpa [List.append_assoc] using hh

end KuriyamaMathlib
