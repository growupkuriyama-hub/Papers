import P11.CFGInterchangeSplice
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-! Compact cut records for the new local-period exchange. Absolute
positions inside the rendered region are unnecessary. A boundary
has no partial code or exterior clip, so a single boundary symbol
works for all boundary ordinals. -/

namespace P11.FixedTyping.Interchange.Literal.PaddedSpan

variable {I A : Type*} {word : I → List A} {l r : List A}
variable {xs ys : List I} {u v u' v' : ℕ}

abbrev CutTag (I : Type*) := Option (Sum ℕ (I × ℕ))

def leftTag (c : PaddedSpan word l r xs u v) : CutTag I :=
  if u < l.length then some (.inl u) else c.body.left.map Sum.inr

def rightClip (_ : PaddedSpan word l r xs u v) : ℕ :=
  v-l.length-(render word xs).length

def rightTag (c : PaddedSpan word l r xs u v) : CutTag I :=
  if 0 < c.rightClip then some (.inl c.rightClip) else c.body.right.map Sum.inr

private theorem left_none (c : PaddedSpan word l r xs u v)
    (hu : u ≤ l.length) : c.body.left = none := by
  cases he : c.body.left with
  | none => rfl
  | some ik =>
    obtain ⟨i,k⟩ := ik
    have ht := c.body.left_strict
    have hb := c.body.prefix_length
    rw [he] at ht
    change 0 < k ∧ k < (word i).length at ht
    simp only [Span.beforeWord,he,front,List.length_append,List.length_take,
      Nat.min_eq_left ht.2.le] at hb
    omega

private theorem suffix_nil (c : PaddedSpan word l r xs u v) (hv : 0 < c.rightClip) :
    c.body.suffix = [] := by
  have hs := congrArg List.length c.body.rendered
  simp only [List.length_append,c.body.prefix_length,c.body.inside_length] at hs
  have hl := c.leftWithin
  unfold rightClip at hv
  apply List.length_eq_zero_iff.mp
  omega

private theorem right_none (c : PaddedSpan word l r xs u v)
    (hv : 0 < c.rightClip) : c.body.right = none := by
  have hn := congrArg List.length (suffix_nil c hv)
  cases he : c.body.right with
  | none => rfl
  | some ik =>
    obtain ⟨i,k⟩ := ik
    have ht := c.body.right_strict
    rw [he] at ht
    change 0 < k ∧ k < (word i).length at ht
    simp only [Span.suffix,he,back,List.length_append,List.length_drop,List.length_nil] at hn
    omega

private theorem optional_side_injective {x y : Option (I × ℕ)}
    (h : x.map (Sum.inr (α := ℕ)) = y.map Sum.inr) : x=y := by
  cases x <;> cases y <;> simp_all

theorem leftTag_sound (c : PaddedSpan word l r xs u v)
    (e : PaddedSpan word l r ys u' v') (h : c.leftTag=e.leftTag) :
    l.drop u=l.drop u' ∧ c.body.left=e.body.left := by
  by_cases a : u<l.length <;> by_cases b : u'<l.length
  · simp only [leftTag,a,b,if_true,Option.some.injEq,Sum.inl.injEq] at h
    exact ⟨by rw [h],(left_none c a.le).trans (left_none e b.le).symm⟩
  · simp only [leftTag,a,b,if_true,if_false] at h
    cases ho : e.body.left <;> simp [ho] at h
  · simp only [leftTag,a,b,if_true,if_false] at h
    cases ho : c.body.left <;> simp [ho] at h
  · simp only [leftTag,a,b,if_false] at h
    exact ⟨by simp [List.drop_eq_nil_of_le (by omega : l.length≤u),
      List.drop_eq_nil_of_le (by omega : l.length≤u')],optional_side_injective h⟩

theorem rightTag_sound (c : PaddedSpan word l r xs u v)
    (e : PaddedSpan word l r ys u' v') (h : c.rightTag=e.rightTag) :
    c.rightClip=e.rightClip ∧ c.body.right=e.body.right := by
  by_cases a : 0<c.rightClip <;> by_cases b : 0<e.rightClip
  · simp only [rightTag,a,b,if_true,Option.some.injEq,Sum.inl.injEq] at h
    exact ⟨h,(right_none c a).trans (right_none e b).symm⟩
  · simp only [rightTag,a,b,if_true,if_false] at h
    cases ho : e.body.right <;> simp [ho] at h
  · simp only [rightTag,a,b,if_true,if_false] at h
    cases ho : c.body.right <;> simp [ho] at h
  · simp only [rightTag,a,b,if_false] at h
    exact ⟨by omega,optional_side_injective h⟩

private theorem left_glue (c : PaddedSpan word l r xs u v) :
    l.take u ++ c.body.beforeWord ++ l.drop u = l ++ c.body.beforeWord := by
  by_cases hu : l.length ≤ u
  · simp [List.drop_eq_nil_of_le hu,List.take_of_length_le hu]
  · have hb : c.body.beforeWord = [] :=
      List.length_eq_zero_iff.mp (c.body.prefix_length.trans (by omega))
    simp [hb,List.take_append_drop]

private theorem right_glue (c : PaddedSpan word l r xs u v) :
    r.take c.rightClip ++ c.body.suffix ++ r.drop c.rightClip = c.body.suffix ++ r := by
  by_cases hv : 0<c.rightClip
  · simp [suffix_nil c hv,List.take_append_drop]
  · simp [show c.rightClip=0 by omega]

/-- Identical compact tags suffice for literal interchange, even
when absolute offsets differ. Every wholly enclosed code is changed
and no partial code or exterior fragment is changed. -/
theorem splice_of_tags (c : PaddedSpan word l r xs u v)
    (e : PaddedSpan word l r ys u' v')
    (hl : c.leftTag=e.leftTag) (hr : c.rightTag=e.rightTag) :
    c.beforeWord ++ e.insideWord ++ c.afterWord = l ++
      render word (c.body.pre ++ piece c.body.left ++ e.body.mid ++ piece c.body.right ++ c.body.post) ++ r := by
  obtain ⟨h₁,h₂⟩ := leftTag_sound c e hl
  obtain ⟨h₃,h₄⟩ := rightTag_sound c e hr
  change v-l.length-(render word xs).length = v'-l.length-(render word ys).length at h₃
  simp only [beforeWord,insideWord,afterWord,← h₁,← h₃]
  calc
    _ = (l.take u ++ c.body.beforeWord ++ l.drop u) ++ e.body.inside ++
          (r.take c.rightClip ++ c.body.suffix ++ r.drop c.rightClip) := by
            simp only [rightClip,List.append_assoc]
    _ = _ := by
      rw [left_glue,right_glue]
      simp only [Span.beforeWord,Span.inside,Span.suffix,← h₂,← h₄,render_append,← front_back,List.append_assoc]

end P11.FixedTyping.Interchange.Literal.PaddedSpan

namespace P11.FixedTyping.Interchange.Literal.GrammarCut

open P11.FixedTyping.BinaryCFG

variable {N I A : Type*} {G : BinaryCFG N A} {word : I → List A}
variable {l r : List A} {xs ys : List I} {X X' Y : N} {u v u' v' : ℕ}

/-- The grammar replay corresponding to the compact literal exchange. -/
theorem Data.exchange_of_tags (c : Data G X word l r xs Y u v)
    (e : Data G X' word l r ys Y u' v') (hl : c.cut.leftTag=e.cut.leftTag)
    (hr : c.cut.rightTag=e.cut.rightTag) :
    (c.context.plug e.sub).yield = l ++
      render word (c.cut.body.pre ++ piece c.cut.body.left ++ e.cut.body.mid ++
        piece c.cut.body.right ++ c.cut.body.post) ++ r := by
  rw [ParseContext.plug_yield,c.fragments.1,e.fragments.2.1,c.fragments.2.2]
  exact c.cut.splice_of_tags e.cut hl hr

abbrev BoundedCutTag (m exterior limit : ℕ) :=
  Option (Sum (Fin exterior) (Fin m × Fin limit))

def tagFits {m : ℕ} (exterior limit : ℕ) : PaddedSpan.CutTag (Fin m) → Prop
  | none => True
  | some (.inl i) => i < exterior
  | some (.inr (_,i)) => i < limit

def boundTag {m exterior limit : ℕ} (c : PaddedSpan.CutTag (Fin m))
    (h : tagFits exterior limit c) : BoundedCutTag m exterior limit :=
  match c with
  | none => none
  | some (.inl i) => some (.inl ⟨i,h⟩)
  | some (.inr (j,i)) => some (.inr (j,⟨i,h⟩))

def unboundTag {m exterior limit : ℕ} :
    BoundedCutTag m exterior limit → PaddedSpan.CutTag (Fin m)
  | none => none
  | some (.inl i) => some (.inl i.val)
  | some (.inr (j,i)) => some (.inr (j,i.val))

theorem unboundTag_boundTag {m exterior limit : ℕ} (c : PaddedSpan.CutTag (Fin m))
    (h : tagFits exterior limit c) : unboundTag (boundTag c h) = c := by
  rcases c with _ | a
  · rfl
  rcases a with a | ⟨j,i⟩ <;> rfl

theorem leftTag_fits {m exterior limit : ℕ} {f : Fin m → List A} {ls rs : List A}
    {zs : List (Fin m)} {lo hi : ℕ} (c : PaddedSpan f ls rs zs lo hi)
    (hL : ls.length ≤ exterior) (hf : ∀ j, (f j).length ≤ limit) :
    tagFits exterior limit c.leftTag := by
  unfold PaddedSpan.leftTag
  split
  next h => exact h.trans_le hL
  next _ =>
    cases he : c.body.left with
    | none => trivial
    | some z =>
      obtain ⟨j,i⟩ := z
      have h := c.body.left_strict
      rw [he] at h
      exact h.2.trans_le (hf j)

theorem rightTag_fits {m exterior limit : ℕ} {f : Fin m → List A} {ls rs : List A}
    {zs : List (Fin m)} {lo hi : ℕ} (c : PaddedSpan f ls rs zs lo hi)
    (hR : rs.length < exterior) (hf : ∀ j, (f j).length ≤ limit) :
    tagFits exterior limit c.rightTag := by
  unfold PaddedSpan.rightTag
  split
  next h =>
    have hb := c.rightBound
    change hi-ls.length-(render f zs).length < exterior
    omega
  next _ =>
    cases he : c.body.right with
    | none => trivial
    | some z =>
      obtain ⟨j,i⟩ := z
      have h := c.body.right_strict
      rw [he] at h
      exact h.2.trans_le (hf j)

/-- Card bound for two compact tags and a nonterminal. This avoids
multiplying an absolute position bound by a tag bound at each cut. -/
theorem compact_record_card [Fintype N] (m exterior limit : ℕ) :
    Fintype.card (N × BoundedCutTag m exterior limit × BoundedCutTag m exterior limit) =
      Fintype.card N * (exterior + m*limit + 1)^2 := by
  simp only [BoundedCutTag,Fintype.card_prod,Fintype.card_option,
    Fintype.card_sum,Fintype.card_fin,pow_two]

end P11.FixedTyping.Interchange.Literal.GrammarCut
