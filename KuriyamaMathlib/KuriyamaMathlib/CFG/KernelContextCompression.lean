import KuriyamaMathlib.CFG.SingletonShortFrames
import KuriyamaMathlib.Distribution.Calculus

/-! Paper 09 thm:principal (Theorem 4.7 of the IJFCS version).

For a finite language with a kernel SPP whose kernel words have length at
most `κ`, the contexts of length at most `2ρ|N|max(κ,1)` of any word `t`
describe the closure of `{t}`.  Unlike the singleton case
(`singleton_short_frames_eq`), several kernel words are allowed: a piece
is replaced by a kernel word chosen to keep a given rejection, so the
argument tracks one rejected word instead of an inclusion of context sets.
The kernels need not be finite or nonempty; only their word lengths are
bounded. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

/-- A word of a closure that is rejected in a context is rejected together
with some kernel word in the same context. -/
theorem closure_reject_kernel (L K : Set (Word α)) (x P S : Word α)
    (hx : x ∈ closure L K) (hrej : P++x++S ∉ L) :
    ∃ e ∈ K, P++e++S ∉ L := by
  by_contra h
  push_neg at h
  exact hrej (hx (P,S) (fun e he => h e he))

/-- Replace each complete child yield of a right-hand side by a kernel word,
keeping one rejection. -/
theorem compress_rhs_reject (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (κ : Nat) (hκ : ∀ A, ∀ e ∈ K A, e.length≤κ)
    (rhs : List (MixedSymbol N α)) :
    ∀ (P S w : Word α), RhsRealizes (LeastClosedLanguage R) rhs w →
      P++w++S∉grammarLanguage R I →
      ∃ w', RhsRealizes (fun A => closure (grammarLanguage R I) (K A)) rhs w' ∧
        P++w'++S∉grammarLanguage R I ∧ w'.length≤rhs.length*max κ 1 := by
  induction rhs with
  | nil =>
    intro P S w hw hrej
    have he : w=[] := hw
    subst w
    exact ⟨[],rfl,hrej,by simp⟩
  | cons s rhs ih =>
    intro P S w hw hrej
    cases s with
    | inr a =>
      obtain ⟨y,rfl,hy⟩ := hw
      obtain ⟨y',hy',hr',hlen⟩ := ih (P++[a]) S y hy
        (by simpa only [List.append_assoc,List.singleton_append] using hrej)
      refine ⟨a::y',⟨y',rfl,hy'⟩,?_,?_⟩
      · simpa only [List.append_assoc,List.singleton_append] using hr'
      · have hh := Nat.le_max_right κ 1
        simp only [List.length_cons,Nat.succ_mul]
        omega
    | inl A =>
      obtain ⟨x,y,rfl,hx,hy⟩ := hw
      have hx' := leastClosed_subset R hK.1 A hx
      obtain ⟨e,he,hre⟩ := closure_reject_kernel (grammarLanguage R I) (K A) x P (y++S)
        hx' (by simpa only [List.append_assoc] using hrej)
      obtain ⟨y',hy',hr',hlen⟩ := ih (P++e) S y hy
        (by simpa only [List.append_assoc] using hre)
      refine ⟨e++y',⟨e,y',rfl,subset_closure _ _ he,hy'⟩,?_,?_⟩
      · simpa only [List.append_assoc] using hr'
      · have hh := (hκ A e he).trans (Nat.le_max_left κ 1)
        simp only [List.length_append,List.length_cons,Nat.succ_mul]
        omega

/-- The prefix spine argument of `compress_prefix_spine`, with the
context-expansion invariant replaced by one rejected word
`P ++ a ++ Y`.  `P` is the already compressed part to the left of the
current node; all ancestor bookkeeping refers to the original minimum
derivation. -/
theorem compress_prefix_spine_reject [Fintype N] [DecidableEq N]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (κ ρ : Nat) (hκ : ∀ A, ∀ e ∈ K A, e.length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (root : N) (hroot : root∈I) (Y : Word α) :
    ∀ (fuel : Nat) (A : N) (p q a b P : Word α) (c k : Nat) (visited : Finset N),
      visited.card+fuel=Fintype.card N →
      CostContext R root A p q c →
      AncestorHistory R root A p q c visited →
      NodeCost R A (a++b) k →
      (∀ j, NodeCost R root (p++(a++b)++q) j → c+k≤j) →
      P++a++Y∉grammarLanguage R I →
      ∃ a', a'++b∈closure (grammarLanguage R I) (K A) ∧
        P++a'++Y∉grammarLanguage R I ∧ a'.length≤ρ*fuel*max κ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro A p q a b P c k visited hcard outer hist bottom hmin _
    have hnot := current_not_in_history R I root A hroot p q (a++b) c k
      visited hist bottom hf hmin
    have hcount : (insert A visited).card≤Fintype.card N := by
      simpa using Finset.card_le_card (Finset.subset_univ (insert A visited))
    have hi : (insert A visited).card=visited.card+1 := by simp [hnot]
    omega
  | succ fuel ih =>
    intro A p q a b P c k visited hcard outer hist bottom hmin hrej
    by_cases ha0 : a=[]
    · subst a
      refine ⟨[],?_,hrej,by simp⟩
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
    obtain ⟨l',hl',hlrej,hlen⟩ := compress_rhs_reject R I K hK κ hκ pre P (u++Y) l
      (costDerives_realizes R _ (leastClosed_closed R) dl)
      (by rw [ha] at hrej; simpa only [List.append_assoc] using hrej)
    have hv : b=v++r := hbr
    have hpost := rhsRealizes_mono (leastClosed_subset R hK.1)
      (costDerives_realizes R _ (leastClosed_closed R) dr)
    have hnext : ∃ u', RhsRealizes (fun B => closure (grammarLanguage R I) (K B)) [s] (u'++v) ∧
        P++l'++u'++Y∉grammarLanguage R I ∧
        u'.length≤(ρ*fuel+1)*max κ 1 := by
      cases s with
      | inr letter =>
        obtain ⟨he,_⟩ := costDerives_one_terminal R letter x nX dx
        refine ⟨u,?_,by simpa only [List.append_assoc] using hlrej,?_⟩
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
        obtain ⟨u',hcat,hrej',hlen'⟩ := ih C (p++l) (r++q) u v (P++l')
          (c+nL+nR+1) k' (insert A visited) hcard'
          (CostContext.child outer hr' dl dr)
          (ancestorHistory_child R root A C p q l r c nL nR pre post visited outer hist hr' dl dr)
          hChild (by
            intro j hj'
            have hh : (p++l)++(u++v)++(r++q)=p++(a++b)++q := by
              rw [ha,hv]; simp only [List.append_assoc]
            have hm := hmin j (by simpa only [hh] using hj')
            omega)
          (by simpa only [List.append_assoc] using hlrej)
        refine ⟨u',⟨u'++v,[],by simp,hcat,rfl⟩,hrej',?_⟩
        exact hlen'.trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨u',hcat,hurej,hlen'⟩ := hnext
    refine ⟨l'++u',?_,by simpa only [List.append_assoc] using hurej,?_⟩
    · apply hK.1 A
      refine ⟨pre++s::post,hr',?_⟩
      have hmid := rhs_realizes_append _ [s] post (u'++v) r hcat hpost
      have hall := rhs_realizes_append _ pre (s::post) l' ((u'++v)++r) hl' (by simpa using hmid)
      simpa only [hv,List.append_assoc] using hall
    · simp only [List.length_append,Nat.mul_succ,Nat.add_mul] at *
      have hle := Nat.mul_le_mul_right (max κ 1) hpre
      simp only [Nat.add_mul,one_mul] at hle
      omega

/-- Left half of Theorem 4.7: an accepted word `a ++ b` and a rejected word
`a ++ Y` with the same left part `a` have a short left part `a'` with the
same acceptance and rejection. -/
theorem kernel_prefix_separator [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (κ ρ : Nat) (hκ : ∀ A, ∀ e ∈ K A, e.length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (a b Y : Word α)
    (hw : a++b∈grammarLanguage R I) (hy : a++Y∉grammarLanguage R I) :
    ∃ a', a'++b∈grammarLanguage R I ∧ a'++Y∉grammarLanguage R I ∧
      a'.length≤ρ*Fintype.card N*max κ 1 := by
  classical
  obtain ⟨root,hroot,hgen⟩ := hw
  obtain ⟨k,hd,hmin⟩ := minimum_node_cost R root (a++b) hgen
  obtain ⟨a',ha',hrej,hlen⟩ := compress_prefix_spine_reject R I K hK κ ρ hκ hρ hf root hroot Y
    (Fintype.card N) root [] [] a b [] 0 k ∅ (by simp) CostContext.root
    (ancestorHistory_empty R root) hd (by
      intro j hj
      have hj' : NodeCost R root (a++b) j := by
        simpa only [List.nil_append,List.append_nil] using hj
      simpa only [Nat.zero_add] using hmin j hj') (by simpa using hy)
  exact ⟨a',((spp_iff R I _).mp hK).2 root hroot ha',by simpa using hrej,hlen⟩

theorem reverse_closure (L K : Set (Word α)) :
    closure (reverseWordSet L) (reverseWordSet K)=reverseWordSet (closure L K) := by
  ext w
  constructor
  · intro hw
    change w.reverse∈closure L K
    intro c hc
    have hd : (c.2.reverse,c.1.reverse)∈frames (reverseWordSet L) (reverseWordSet K) := by
      intro y hy
      change y.reverse∈K at hy
      change (c.2.reverse++y++c.1.reverse).reverse∈L
      have hh := hc y.reverse hy
      simpa [List.reverse_append,List.append_assoc] using hh
    have hh := hw _ hd
    change (c.2.reverse++w++c.1.reverse).reverse∈L at hh
    simpa [List.reverse_append,List.append_assoc] using hh
  · intro hw c hc
    change w.reverse∈closure L K at hw
    have hd : (c.2.reverse,c.1.reverse)∈frames L K := by
      intro y hy
      have hh := hc y.reverse (by change y.reverse.reverse∈K; simpa using hy)
      change (c.1++y.reverse++c.2).reverse∈L at hh
      simpa [List.reverse_append,List.append_assoc] using hh
    have hh := hw _ hd
    change (c.1++w++c.2).reverse∈L
    simpa [List.reverse_append,List.append_assoc] using hh

theorem reverse_kernel_spp (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (h : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A))) :
    SoundPrefixedPoint (reverseMixedRules R) I
      (fun A => closure (grammarLanguage (reverseMixedRules R) I) (reverseWordSet (K A))) := by
  have he : (fun A => closure (grammarLanguage (reverseMixedRules R) I) (reverseWordSet (K A))) =
      (fun A => reverseWordSet (closure (grammarLanguage R I) (K A))) := by
    funext A
    rw [reverse_grammarLanguage,reverse_closure]
  rw [he]
  apply (spp_iff _ _ _).mpr
  refine ⟨reverse_grammarClosed R _ h.1,?_⟩
  intro A hA w hw
  rw [reverse_grammarLanguage]
  change w.reverse ∈ grammarLanguage R I
  exact ((spp_iff R I _).mp h).2 A hA hw

/-- Right half of Theorem 4.7, through reversal. -/
theorem kernel_suffix_separator [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (κ ρ : Nat) (hκ : ∀ A, ∀ e ∈ K A, e.length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (a b Z : Word α)
    (hw : a++b∈grammarLanguage R I) (hz : Z++b∉grammarLanguage R I) :
    ∃ b', a++b'∈grammarLanguage R I ∧ Z++b'∉grammarLanguage R I ∧
      b'.length≤ρ*Fintype.card N*max κ 1 := by
  have hf' : (grammarLanguage (reverseMixedRules R) I).Finite := by
    rw [reverse_grammarLanguage]
    exact hf.preimage (show Function.Injective (List.reverse : Word α → Word α) from
      fun x y h => by simpa using congrArg List.reverse h).injOn
  have hr : ∀ A rhs, reverseMixedRules R A rhs → rhs.length≤ρ := by
    intro A rhs h
    simpa using hρ A rhs.reverse h
  have hκ' : ∀ A, ∀ e ∈ reverseWordSet (K A), e.length≤κ := by
    intro A e he
    have hh := hκ A e.reverse he
    simpa using hh
  have hw' : b.reverse++a.reverse∈grammarLanguage (reverseMixedRules R) I := by
    rw [reverse_grammarLanguage]
    change (b.reverse++a.reverse).reverse∈grammarLanguage R I
    simpa [List.reverse_append] using hw
  have hz' : b.reverse++Z.reverse∉grammarLanguage (reverseMixedRules R) I := by
    rw [reverse_grammarLanguage]
    change (b.reverse++Z.reverse).reverse∉grammarLanguage R I
    simpa [List.reverse_append] using hz
  obtain ⟨v,hv,hvz,hlen⟩ := kernel_prefix_separator (reverseMixedRules R) I
    (fun A => reverseWordSet (K A)) (reverse_kernel_spp R I K hK) κ ρ hκ' hr hf'
    b.reverse a.reverse Z.reverse hw' hz'
  rw [reverse_grammarLanguage] at hv hvz
  refine ⟨v.reverse,?_,?_,by simpa using hlen⟩
  · change (v++a.reverse).reverse∈grammarLanguage R I at hv
    simpa [List.reverse_append] using hv
  · change (v++Z.reverse).reverse∉grammarLanguage R I at hvz
    simpa [List.reverse_append] using hvz

theorem kernel_short_separator [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (κ ρ : Nat) (hκ : ∀ A, ∀ e ∈ K A, e.length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (p q t x : Word α)
    (ht : p++t++q∈grammarLanguage R I)
    (hx : p++x++q∉grammarLanguage R I) :
    ∃ c∈boundedSingletonFrames (grammarLanguage R I) t (2*(ρ*Fintype.card N*max κ 1)),
      c.1++x++c.2∉grammarLanguage R I := by
  obtain ⟨p',hp',hbad,hplen⟩ := kernel_prefix_separator R I K hK κ ρ hκ hρ hf p (t++q) (x++q)
    (by simpa only [List.append_assoc] using ht) (by simpa only [List.append_assoc] using hx)
  obtain ⟨q',hq',hbad',hqlen⟩ := kernel_suffix_separator R I K hK κ ρ hκ hρ hf (p'++t) q (p'++x)
    (by simpa only [List.append_assoc] using hp') (by simpa only [List.append_assoc] using hbad)
  refine ⟨(p',q'),⟨hq',?_⟩,hbad'⟩
  change p'.length + q'.length ≤ 2 * (ρ * Fintype.card N * max κ 1)
  omega

/-- Theorem 4.7, first statement: `D_B(t)^◁ = {t}^▷◁` for every word `t`. -/
theorem kernel_short_frames_eq [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (κ ρ : Nat) (hκ : ∀ A, ∀ e ∈ K A, e.length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (t : Word α) :
    exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) t (2*(ρ*Fintype.card N*max κ 1))) =
      closure (grammarLanguage R I) {t} := by
  classical
  apply Set.Subset.antisymm
  · intro x hx c hc
    by_contra hbad
    obtain ⟨d,hd,hn⟩ := kernel_short_separator R I K hK κ ρ hκ hρ hf
      c.1 c.2 t x (hc t (by simp)) hbad
    exact hn (hx d hd)
  · intro x hx c hc
    apply hx c
    intro w hw
    have he : w=t := hw
    subst w
    exact hc.1

/-- Theorem 4.7, consequence: an SPP with principal components `{g A}^▷◁`
is given by the bounded contexts of the generators. -/
theorem principal_short_frame_spp [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (κ ρ : Nat) (hκ : ∀ A, ∀ e ∈ K A, e.length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (g : N → Word α)
    (hX : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {g A})) :
    SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) (g A) (2*(ρ*Fintype.card N*max κ 1)))) := by
  have he : (fun A => exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) (g A) (2*(ρ*Fintype.card N*max κ 1)))) =
      (fun A => closure (grammarLanguage R I) {g A}) := by
    funext A
    exact kernel_short_frames_eq R I K hK κ ρ hκ hρ hf (g A)
  rw [he]
  exact hX

/-- A kernel closure is principal exactly when its contexts are those of
one word. -/
theorem closure_principal_iff (L K : Set (Word α)) (g : Word α) :
    closure L K = closure L {g} ↔ frames L K = frames L {g} := by
  constructor
  · intro h
    rw [← frames_closure L K, ← frames_closure L {g}, h]
  · intro h
    change exemplars L (frames L K) = exemplars L (frames L {g})
    rw [h]

/-- Theorem 4.7 applied to the kernel SPP itself when its closures are
principal (no extra SPP needed). -/
theorem kernel_principal_short_frame_spp [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (κ ρ : Nat) (hκ : ∀ A, ∀ e ∈ K A, e.length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (g : N → Word α)
    (hg : ∀ A, frames (grammarLanguage R I) (K A) = frames (grammarLanguage R I) {g A}) :
    SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) (g A) (2*(ρ*Fintype.card N*max κ 1)))) := by
  apply principal_short_frame_spp R I K hK κ ρ hκ hρ hf g
  have he : (fun A => closure (grammarLanguage R I) {g A}) =
      (fun A => closure (grammarLanguage R I) (K A)) := by
    funext A
    exact ((closure_principal_iff _ _ _).mpr (hg A)).symm
  rw [he]
  exact hK

/-- Typed kernel presentations reduce to the untyped statement
(Lemma 3.5): the bounded contexts of principal generators give an SPP of
the same grammar, and restricted to the fibres the typed SPP itself. -/
theorem typed_kernel_principal_short_frame_spp [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (obs : Word α → M) (τ : N → M)
    (hHom : ∀ A, K A ⊆ fiber obs (τ A))
    (hType : RuleFiberConsistent R obs τ)
    (hK : SoundPrefixedPoint R I (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A)))
    (κ ρ : Nat) (hκ : ∀ A, ∀ e ∈ K A, e.length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (g : N → Word α)
    (hg : ∀ A, frames (grammarLanguage R I) (K A) = frames (grammarLanguage R I) {g A}) :
    SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) (g A) (2*(ρ*Fintype.card N*max κ 1))) ∩
        fiber obs (τ A)) := by
  have hu := (typed_kernel_spp_iff R I obs τ K hHom hType).mp hK
  have he : (fun A => exemplars (grammarLanguage R I)
      (boundedSingletonFrames (grammarLanguage R I) (g A) (2*(ρ*Fintype.card N*max κ 1))) ∩
        fiber obs (τ A)) =
      (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A)) := by
    funext A
    unfold typedClosure
    rw [kernel_short_frames_eq R I K hu κ ρ hκ hρ hf (g A),
      (closure_principal_iff _ _ _).mpr (hg A)]
  rw [he]
  exact hK

/-- The size bound of Theorem 4.7, with `a = ρ|N|`. -/
theorem principal_frame_parameter_bound (a κ ell : Nat)
    (h : ell ≤ 2 * (a * max κ 1)) :
    a * max ell 1 ≤ 2 * (a * max κ 1)^2 :=
  singleton_frame_parameter_bound a κ ell h

end KuriyamaMathlib
