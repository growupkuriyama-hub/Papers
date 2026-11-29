import KuriyamaMathlib.Families.WeakFCPContextExclusion
import KuriyamaMathlib.Families.WeakFCPShapeReduction

/-! Complete the logical reduction from opposite count imbalances
to the required category shape. The central dollar or nonempty
diagonal block cannot be consumed by the a/b/hash prefix or a/b
suffix. The empty diagonal case is handled separately. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

theorem trim_protected_middle (p x q u mid z : Word Letter)
    (hp : p∈V) (hq : q∈V0) (hu : u∈V) (hz : z∈V0)
    (first last : Letter) (rest front : Word Letter)
    (hf : mid=first::rest) (hl : mid=front++[last])
    (hfirst : first≠a ∧ first≠b ∧ first≠hash)
    (hlast : last≠a ∧ last≠b)
    (he : p++x++q=u++mid++z) :
    ∃ u'∈V, ∃ z'∈V0, x=u'++mid++z' := by
  have hpLen : p.length≤u.length := by
    by_contra hn
    obtain ⟨v,hp',hv⟩ := append_prefix_compare
      (by simpa only [List.append_assoc] using he :
        p++(x++q)=u++(mid++z)) (by omega)
    have hvV := (V_parts (hp' ▸ hp)).2
    cases v with
    | nil => simp [hp'] at hn
    | cons t vs =>
      have hh : first::(rest++z)=t::(vs++(x++q)) := by
        simpa only [hf,List.cons_append] using hv
      have ht := (List.cons.inj hh).1
      subst t
      exact (V_excludes hvV first hfirst.1 hfirst.2.1 hfirst.2.2) (by simp)
  have hqLen : q.length≤z.length := by
    by_contra hn
    obtain ⟨v,hq',hv⟩ := append_suffix_compare
      (a:=u++mid) (b:=z) (l:=p++x) (r:=q) he.symm (by omega)
    have hv0 := (V0_parts (hq' ▸ hq)).1
    have hvne : v≠[] := by
      intro h
      simp [h,hq'] at hn
    have hlast' := V0_suffix_last (p++x) v (u++front) last hv0 hvne
      (by simpa only [hl,List.append_assoc] using hv.symm)
    exact hlast'.elim hlast.1 hlast.2
  obtain ⟨u',hu',he'⟩ := append_prefix_compare
    (a:=u) (b:=mid++z) (l:=p) (r:=x++q)
    (by simpa only [List.append_assoc] using he.symm) hpLen
  obtain ⟨z',hz',hx⟩ := append_suffix_compare
    (a:=x) (b:=q) (l:=u'++mid) (r:=z)
    (by simpa only [List.append_assoc] using he') hqLen
  exact ⟨u',(V_parts (hu' ▸ hu)).2,z',(V0_parts (hz' ▸ hz)).1,hx⟩

theorem trim_mirror_completion (p x q : Word Letter)
    (hp : p∈V) (hq : q∈V0) (he : p++x++q∈L1) :
    ∃ u∈V, ∃ z∈V0, x=u++[dollar]++z := by
  obtain ⟨u,hu,h⟩ := he
  exact trim_protected_middle p x q u [dollar] (eraseHash u).reverse
    hp hq hu (eraseHash_reverse_V0 hu) dollar dollar [] [] rfl rfl
    (by decide) (by decide) h

theorem trim_diagonal_completion (p x q u z : Word Letter) (i : Nat)
    (hp : p∈V) (hq : q∈V0) (hu : u∈V) (hz : z∈V0)
    (he : p++x++q=u++diagWord i++z) :
    ∃ u'∈V, ∃ z'∈V0, x=u'++diagWord i++z' := by
  cases i with
  | zero =>
    have hV : p++x++q∈V := by
      rw [he]
      simpa [diagWord,powWord] using V_append _ _ hu (V0_subset_V hz)
    have hx := (V_parts (V_parts hV).1).2
    exact ⟨x,hx,[],by simp [V0],by simp [diagWord,powWord]⟩
  | succ i =>
    let rest := powWord c i++powWord d (i+1)++powWord e (i+1)
    let front := powWord c (i+1)++powWord d (i+1)++powWord e i
    have hf : diagWord (i+1)=c::rest := by
      simp only [diagWord,powWord,List.replicate_succ,List.cons_append,rest]
    have hl : diagWord (i+1)=front++[e] := by
      have h : powWord e (i+1)=powWord e i++[e] := by
        simp [powWord,List.replicate_add]
      simp only [diagWord,front,h,List.append_assoc]
    exact trim_protected_middle p x q u (diagWord (i+1)) z hp hq hu hz
      c e rest front hf hl (by decide) (by decide) he

theorem L1_has_dollar {w : Word Letter} (h : w∈L1) : dollar∈w := by
  obtain ⟨v,hv,rfl⟩ := h
  simp

theorem L2_no_dollar {w : Word Letter} (h : w∈L2) : dollar∉w := by
  obtain ⟨v,hv,t,ht,z,hz,i,j,_,rfl⟩ := h
  simp [List.mem_append,powWord,dollar_free_V0 v hv,
    dollar_free_V t (hashTail_subset_V ht),dollar_free_V0 z hz]

theorem L3_counts {w : Word Letter} (h : w∈L3) : w.count d=w.count e := by
  obtain ⟨v,hv,t,ht,z,hz,i,j,_,rfl⟩ := h
  simp only [List.count_append,pow_count_same,pow_count_other d c (by decide),
    pow_count_other d e (by decide),pow_count_other e c (by decide),
    pow_count_other e d (by decide),
    V0_count_zero hv d (by decide) (by decide),V0_count_zero hv e (by decide) (by decide),
    V_count_zero (hashTail_subset_V ht) d (by decide) (by decide) (by decide),
    V_count_zero (hashTail_subset_V ht) e (by decide) (by decide) (by decide),
    V0_count_zero hz d (by decide) (by decide),V0_count_zero hz e (by decide) (by decide),
    Nat.zero_add,Nat.add_zero]

theorem L2_diagonal_of_counts {w : Word Letter} (h : w∈L2)
    (hc : w.count d=w.count e) : ∃ u∈V, ∃ z∈V0, ∃ i : Nat, w=u++diagWord i++z := by
  obtain ⟨v,hv,t,ht,z,hz,i,j,_,he⟩ := h
  rw [he] at hc
  simp only [List.count_append,pow_count_same,pow_count_other d c (by decide),
    pow_count_other d e (by decide),pow_count_other e c (by decide),
    pow_count_other e d (by decide),
    V0_count_zero hv d (by decide) (by decide),V0_count_zero hv e (by decide) (by decide),
    V_count_zero (hashTail_subset_V ht) d (by decide) (by decide) (by decide),
    V_count_zero (hashTail_subset_V ht) e (by decide) (by decide) (by decide),
    V0_count_zero hz d (by decide) (by decide),V0_count_zero hz e (by decide) (by decide),
    Nat.zero_add,Nat.add_zero] at hc
  have hij : i=j := by omega
  subst j
  exact ⟨v++t,V_append _ _ (V0_subset_V hv) (hashTail_subset_V ht),z,hz,i,
    by simpa only [diagWord,List.append_assoc] using he⟩

theorem imbalance_prefix_V (w : Word Letter) (hw : w∈V0) (m : Nat) :
    w++[hash]++powWord a m∈V :=
  V_append _ _ (V_append _ _ (V0_subset_V hw) (by simp [V]))
    (V0_subset_V (powWord_V0 a (Or.inl rfl) m))

theorem category_shape_of_imbalance {N : Type*} (R : MixedRules N Letter)
    (I : Set N) (hL : grammarLanguage R I=Lprime) (H : KYImbalanceWitness R I) :
    ∃ D : N, (∃ x∈V, ∃ y∈V0, x++[dollar]++y∈LeastClosedLanguage R D) ∧
      CategoryShape (LeastClosedLanguage R D) := by
  obtain ⟨D,x,y,hx,hy,hyield,⟨w,z,m,hw,hz,hzne,hab,hreachA⟩,
    ⟨w',z',m',hw',hz',hz'ne,hba,hreachB⟩⟩ := H
  refine ⟨D,⟨x,hx,y,hy,hyield⟩,?_⟩
  intro v hv
  have hA := reaching_context_sound R I _ (leastClosed_spp R I) hreachA v hv
  have hB := reaching_context_sound R I _ (leastClosed_spp R I) hreachB v hv
  rw [hL] at hA hB
  have hA' := completion_a_heavy w z v m hw hz hzne hab hA
  have hB' := completion_b_heavy w' z' v m' hw' hz' hz'ne hba hB
  have hp := imbalance_prefix_V w hw m
  have hp' := imbalance_prefix_V w' hw' m'
  rcases hA' with h1 | h2
  · exact Or.inl (trim_mirror_completion _ v z hp hz h1)
  · have hB3 : w'++[hash]++powWord a m'++v++z'∈L3 := by
      rcases hB' with h1' | h3
      · have hd := L1_has_dollar h1'
        have hpD := dollar_free_V _ hp'
        have hzD := dollar_free_V0 _ hz'
        have hvD : dollar∈v := by
          change dollar∈(w'++[hash]++powWord a m')++v++z' at hd
          simp only [List.mem_append] at hd
          rcases hd with (h | h) | h
          · exact False.elim (hpD h)
          · exact h
          · exact False.elim (hzD h)
        exact False.elim (L2_no_dollar h2
          (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hvD)))))
      · exact h3
    have hcount := L3_counts hB3
    change ((w'++[hash]++powWord a m')++v++z').count d =
      ((w'++[hash]++powWord a m')++v++z').count e at hcount
    rw [List.count_append,List.count_append,List.count_append,List.count_append,
      V_count_zero hp' d (by decide) (by decide) (by decide),
      V_count_zero hp' e (by decide) (by decide) (by decide),
      V0_count_zero hz' d (by decide) (by decide),
      V0_count_zero hz' e (by decide) (by decide)] at hcount
    simp only [Nat.zero_add,Nat.add_zero] at hcount
    have hcountA : ((w++[hash]++powWord a m)++v++z).count d =
        ((w++[hash]++powWord a m)++v++z).count e := by
      rw [List.count_append,List.count_append,List.count_append,List.count_append,
        V_count_zero hp d (by decide) (by decide) (by decide),
        V_count_zero hp e (by decide) (by decide) (by decide),
        V0_count_zero hz d (by decide) (by decide),
        V0_count_zero hz e (by decide) (by decide)]
      simpa only [Nat.zero_add,Nat.add_zero] using hcount
    obtain ⟨u,hu,t,ht,i,he⟩ := L2_diagonal_of_counts h2 hcountA
    exact Or.inr (trim_diagonal_completion _ v z u t i hp hz hu ht he)

theorem ky_mirror_category : KYMirrorCategory := by
  intro N hN R I hf hL
  letI : Fintype N := hN
  obtain ⟨F,hF⟩ := hf
  let ρ := F.sup (fun p => p.2.length)
  have hρ : ∀ A rhs, R A rhs → rhs.length≤ρ := by
    intro A rhs hr
    exact Finset.le_sup (f := fun p => p.2.length) ((hF A rhs).mpr hr)
  exact category_shape_of_imbalance R I hL
    (ky_imbalance_of_loops R I (ky_loop_witness R I hL ρ hρ))

theorem weakFCP_not_typed (k : Nat) :
    Lplus ∉ LanguageClass indicatorObservation .weakFrame k :=
  weakFCP_not_typed_of_mirror ky_mirror_category k

end KuriyamaMathlib.WeakFCPWitness
