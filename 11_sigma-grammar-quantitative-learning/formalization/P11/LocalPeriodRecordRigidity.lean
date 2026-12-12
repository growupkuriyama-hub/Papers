import P11.LocalPeriodBalancedExchange
import P11.CFGInterchangeRigidity

/-! Equal literal compact records constrain the exact inside sets
for the revised signed-sum family. No uniqueness of code spelling
or of the derivation is assumed. -/

namespace P11.FixedTyping.Interchange.Literal.GrammarCut

open P11.FixedTyping.LocalPeriod FreeMonoid BinaryCFG CodeWeights

variable {N A I M : Type*} [DecidableEq I] [Monoid M] {G : BinaryCFG N A}
variable {a z : FreeMonoid A} {s : FreeMonoid A →* M}

omit [DecidableEq I] in
private theorem mid_sublist' {word : I → List A} {xs : List I} {u v : ℕ}
    (c : Span word xs u v) : c.mid.Sublist xs := by
  have h : c.mid.Sublist (((c.pre++piece c.left)++c.mid)++piece c.right++c.post) :=
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
      |>.trans (List.sublist_append_left _ _)
  exact Eq.mp (congrArg (List.Sublist c.mid) c.decompose.symm) h

omit [DecidableEq I] in
private theorem word_render (word : I → List A) (d : I → ℕ) (xs : List I) :
    ofList (render word xs)=(xs.map (fun i => ((d i,ofList (word i)) : ℕ× FreeMonoid A).2)).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [render_cons,ofList_append,List.map_cons,List.prod_cons,ih]

omit [DecidableEq I] in
private theorem normalized_indices (D : ℕ) (word : I → List A) (d : I → ℕ) (xs : List I)
    (hCollapse : WordDist G.lang (z*z) (a^D*z)) (hn : xs≠[])
    (hCode : ∀ i∈xs, WordDist G.lang (ofList (word i)) (a^(d i)*z) ∧
      WordDist G.lang (z*a^(d i)) (a^(d i)*z)) :
    WordDist G.lang (ofList (render word xs))
      (a^((xs.map (fun i => d i+D)).sum-D)*z) := by
  let cs := xs.map (fun i => ((d i,ofList (word i)) : ℕ×FreeMonoid A))
  have hne : cs≠[] := fun h => hn (List.map_eq_nil_iff.mp h)
  obtain ⟨n,hn',hwd⟩ := codes_have_total D hCollapse cs hne (by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact hCode i hi)
  have hq : n=(xs.map (fun i => d i+D)).sum-D := by
    simp only [cs,List.map_map,Function.comp_def] at hn'
    omega
  rw [hq] at hwd
  simpa only [cs,List.map_map,Function.comp_def,word_render word d] using hwd

/-- If two balanced cuts have the same label and two compact tags,
their inside index lists agree up to permutation. The bound on the
original total guarantees the spliced total cannot differ by a full
intrinsic period. -/
theorem compact_inside_perm
    (subst : ∀ {x y : FreeMonoid A}, x≠1 → y≠1 → s x=s y →
      CommonContext G.lang x y → WordDist G.lang x y)
    (he : s a*s a=s a) (ha : a≠1) (hp : ∀ i > 0, a^i ≠ 1)
    {R D : ℕ} (hPos : 0<D)
    (hSmall : ∀ i, 0 < i → i < R → ¬ WordDist G.lang a (a^(1+i)))
    (word : I → List A) (d : I → ℕ) {xs ys zs : List I}
    (hN : xs.Nodup) (hy : ys.Perm xs) (hz : zs.Perm xs)
    (hSums : DistinctSums (xs.map (fun i => d i+D)))
    (hV : (xs.map (fun i => d i+D)).sum<R)
    (hCollapse : WordDist G.lang (z*z) (a^D*z))
    (hCode : ∀ i∈xs, D≤d i ∧ WordDist G.lang (ofList (word i)) (a^(d i)*z) ∧
      WordDist G.lang (z*a^(d i)) (a^(d i)*z))
    {l r : List A} {X X' Y : N} {u v u' v' : ℕ}
    (c : Data G X word l r ys Y u v) (e : Data G X' word l r zs Y u' v')
    (hX : X∈G.initial) (hOutside : c.cut.body.mid.length<ys.length)
    (hL : c.cut.leftTag=e.cut.leftTag) (hR : c.cut.rightTag=e.cut.rightTag) :
    c.cut.body.mid.Perm e.cut.body.mid := by
  let C := c.cut.body
  let E := e.cut.body
  let out := C.pre++piece C.left
  let tail := piece C.right++C.post
  let j := out++E.mid++tail
  let f := fun i => d i+D
  let V := (xs.map f).sum
  have hBody : ys=out++C.mid++tail := by simpa only [out,tail,List.append_assoc] using C.decompose
  have hMid₁ := mid_sublist' C
  have hMid₂ := mid_sublist' E
  have hn₁ := (hy.nodup_iff.mpr hN).sublist hMid₁
  have hn₂ := (hz.nodup_iff.mpr hN).sublist hMid₂
  have hm₁ i (hi : i∈C.mid) := hy.mem_iff.mp (hMid₁.subset hi)
  have hm₂ i (hi : i∈E.mid) := hz.mem_iff.mp (hMid₂.subset hi)
  have hjMem : ∀ i∈j, i∈xs := by
    intro i hi
    simp only [j,List.mem_append] at hi
    rcases hi with (hl|hm)|hr
    · exact hy.mem_iff.mp (hBody ▸ (by simp [hl] : i∈out++C.mid++tail))
    · exact hm₂ i hm
    · exact hy.mem_iff.mp (hBody ▸ (by simp [hr] : i∈out++C.mid++tail))
  have hOut : (out++tail)≠[] := by
    intro hn
    have hm := congrArg List.length hn
    have ht := congrArg List.length hBody
    simp only [List.length_append,List.length_nil] at hm ht
    change C.mid.length<ys.length at hOutside
    omega
  have hYn : ys≠[] := by
    intro hn
    simp [hn] at hOutside
  have hJn : j≠[] := by
    intro hj
    have he := congrArg List.length hj
    simp only [j,List.length_append,List.length_nil] at he
    exact hOut (List.length_eq_zero_iff.mp (by simp only [List.length_append]; omega))
  have hV₀ : (ys.map f).sum=V := (hy.map f).sum_eq
  have hC₁ := mask_sublist_sum f hN hn₁ hm₁
  have hC₂ := mask_sublist_sum f hN hn₂ hm₂
  have hSplit₁ : (ys.map f).sum=(out.map f).sum+(C.mid.map f).sum+(tail.map f).sum := by
    calc
      _ = ((out++C.mid++tail).map f).sum := congrArg (fun q => (q.map f).sum) hBody
      _ = _ := by simp only [List.map_append,List.sum_append]
  have hSplit₂ : (j.map f).sum=(out.map f).sum+(E.mid.map f).sum+(tail.map f).sum := by
    simp only [j,List.map_append,List.sum_append]
  have hVj : (j.map f).sum=V-selectedSum (xs.map f) (mask xs C.mid)+
      selectedSum (xs.map f) (mask xs E.mid) := by
    rw [hC₁,hC₂,hSplit₂]
    omega
  have hLeft : D < V-selectedSum (xs.map f) (mask xs C.mid) := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hOut
    have hI : i∈xs := hy.mem_iff.mp (hBody ▸ (by
      rcases List.mem_append.mp hi with h|h <;> simp [h] : i∈out++C.mid++tail))
    have hS : f i≤((out++tail).map f).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have hiD := (hCode i hI).1
    rw [List.map_append,List.sum_append] at hS
    rw [hC₁]
    change d i+D≤(out.map f).sum+(tail.map f).sum at hS
    omega
  have hNorm₁ := normalized_indices D word d ys hCollapse hYn
    (fun i hi => (hCode i (hy.mem_iff.mp hi)).2)
  have hNorm₂ := normalized_indices D word d j hCollapse hJn (fun i hi => (hCode i (hjMem i hi)).2)
  have hAcc₁ := (c.context.plug c.sub).mem_lang hX
  rw [c.original] at hAcc₁
  have hAcc₂ := (c.context.plug e.sub).mem_lang hX
  rw [c.exchange_of_tags e hL hR] at hAcc₂
  have hAcc₂' : ofList (l++render word j++r)∈G.lang := by
    simpa only [j,out,tail,List.append_assoc] using hAcc₂
  have hA₁ := (hNorm₁ (ofList l) (ofList r)).mp (by simpa only [ofList_append,mul_assoc] using hAcc₁)
  have hA₂ := (hNorm₂ (ofList l) (ofList r)).mp (by simpa only [ofList_append,mul_assoc] using hAcc₂')
  change ofList l*(a^((ys.map f).sum-D)*z)*ofList r∈G.lang at hA₁
  change ofList l*(a^((j.map f).sum-D)*z)*ofList r∈G.lang at hA₂
  rw [hV₀] at hA₁
  rw [hVj] at hA₂
  apply mask_perm hn₁ hn₂ hm₁ hm₂
  exact exchange_mask_eq subst he ha hp hV hSmall hSums le_rfl
    (by simp [mask]) (by simp [mask]) hLeft hA₁ hA₂

end P11.FixedTyping.Interchange.Literal.GrammarCut
