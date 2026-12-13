import P11.LiteralInterchangeGeometry

namespace P11.FixedTyping.Interchange.Literal

open P11.FixedTyping.BinaryCFG

variable {I A N : Type*} {word : I → List A} {G : BinaryCFG N A} {X : N}

theorem starts_shift (off k : ℕ) (xs : List I) :
    starts word (off+k) xs = (starts word k xs).map (off+·) := by
  induction xs generalizing k with
  | nil => rfl
  | cons i xs ih => simp [starts,Nat.add_assoc,ih]

private theorem fragment_unique {p m s u v w : List A}
    (h : p++m++s = u++v++w) (hp : p.length = u.length)
    (hm : m.length = v.length) : p=u ∧ m=v ∧ s=w := by
  have he : p++(m++s) = u++(v++w) := by simpa [List.append_assoc] using h
  have hp' := congrArg (List.take p.length) he
  rw [List.take_left,hp,List.take_left] at hp'
  subst u
  have hvw := List.append_cancel_left he
  have hm' := congrArg (List.take m.length) hvw
  rw [List.take_left,hm,List.take_left] at hm'
  subst v
  exact ⟨rfl,rfl,List.append_cancel_left hvw⟩

/-- Fixed exterior clips do not need a boundary tag. Their cut words
are determined by absolute offsets and the common code-region length. -/
structure PaddedSpan (word : I → List A) (l r : List A) (xs : List I) (u v : ℕ) where
  body : Span word xs (u-l.length) (min (v-l.length) (render word xs).length)
  leftWithin : u < l.length+(render word xs).length
  rightWithin : l.length < v
  rightBound : v ≤ l.length+(render word xs).length+r.length

namespace PaddedSpan

variable {l r : List A} {xs ys : List I} {u v : ℕ}

def beforeWord (c : PaddedSpan word l r xs u v) : List A :=
  l.take u ++ c.body.beforeWord
def insideWord (c : PaddedSpan word l r xs u v) : List A :=
  l.drop u ++ c.body.inside ++ r.take (v-l.length-(render word xs).length)
def afterWord (c : PaddedSpan word l r xs u v) : List A :=
  c.body.suffix ++ r.drop (v-l.length-(render word xs).length)

private theorem leftGlue (c : PaddedSpan word l r xs u v) :
    l.take u ++ c.body.beforeWord ++ l.drop u = l ++ c.body.beforeWord := by
  by_cases hu : l.length ≤ u
  · simp [List.drop_eq_nil_of_le hu,List.take_of_length_le hu]
  · have hb : c.body.beforeWord = [] :=
      List.length_eq_zero_iff.mp (c.body.prefix_length.trans (by omega))
    simp [hb,List.take_append_drop]

private theorem rightGlue (c : PaddedSpan word l r xs u v) :
    r.take (v-l.length-(render word xs).length) ++ c.body.suffix ++
      r.drop (v-l.length-(render word xs).length) = c.body.suffix ++ r := by
  by_cases hv : v ≤ l.length+(render word xs).length
  · simp [show v-l.length-(render word xs).length=0 by omega]
  · have hs := congrArg List.length c.body.rendered
    simp only [List.length_append,c.body.prefix_length,c.body.inside_length] at hs
    have hh := c.leftWithin
    have hb : c.body.suffix = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hb,List.take_append_drop]

theorem splice (c : PaddedSpan word l r xs u v)
    (e : PaddedSpan word l r ys u v)
    (hw : (render word xs).length = (render word ys).length)
    (hl : c.body.left = e.body.left) (hr : c.body.right = e.body.right) :
    c.beforeWord ++ e.insideWord ++ c.afterWord = l ++
      render word (c.body.pre ++ piece c.body.left ++ e.body.mid ++ piece c.body.right ++ c.body.post) ++ r := by
  simp only [beforeWord,insideWord,afterWord]
  have ht := congrArg (fun n => r.take (v-l.length-n)) hw
  dsimp only at ht
  rw [← ht]
  calc
    _ = (l.take u ++ c.body.beforeWord ++ l.drop u) ++ e.body.inside ++
          (r.take (v-l.length-(render word xs).length) ++ c.body.suffix ++
            r.drop (v-l.length-(render word xs).length)) := by simp [List.append_assoc]
    _ = _ := by
      rw [c.leftGlue,c.rightGlue]
      simp only [Span.beforeWord,Span.inside,Span.suffix,← hl,← hr,render_append,← front_back,List.append_assoc]

theorem rendered (c : PaddedSpan word l r xs u v) :
    l ++ render word xs ++ r = c.beforeWord ++ c.insideWord ++ c.afterWord := by
  rw [c.splice c rfl rfl rfl,← c.body.decompose]

theorem before_length (c : PaddedSpan word l r xs u v) :
    c.beforeWord.length = u := by
  simp only [beforeWord,List.length_append,List.length_take,c.body.prefix_length]
  omega

theorem inside_length (c : PaddedSpan word l r xs u v) :
    c.insideWord.length = v-u := by
  simp only [insideWord,List.length_append,List.length_take,List.length_drop,c.body.inside_length]
  have h := c.rightBound
  have hu := c.leftWithin
  have hv := c.rightWithin
  omega

/-- The clipped positions give precisely the same marked starts as the
original, absolute interval. No marks occur in the fixed exterior. -/
theorem count (c : PaddedSpan word l r xs u v)
    (hp : ∀ i ∈ xs, 0 < (word i).length) :
    (intervalMarks (marks word l.length xs) u (v-u)).card =
      c.body.mid.length + (piece c.body.right).length := by
  obtain ⟨hg₁,hg₂⟩ := c.body.geometry
  have hright := c.rightWithin
  have hleft := c.leftWithin
  have huv : u ≤ v := by omega
  have he : intervalMarks (marks word l.length xs) u (v-u) =
      intervalMarks (marks word l.length xs) (l.length+(u-l.length))
        (min (v-l.length) (render word xs).length-(u-l.length)) := by
    ext j
    simp only [intervalMarks,Finset.mem_filter]
    constructor
    · rintro ⟨hj,a,b⟩
      have h₁ := marks_lower _ _ hj
      have h₂ := marks_upper _ _ hp hj
      have h₃ := c.rightWithin
      exact ⟨hj,by omega,by omega⟩
    · rintro ⟨hj,a,b⟩
      have h₁ := c.rightWithin
      exact ⟨hj,by omega,by omega⟩
  rw [he,c.body.count _ hp]

end PaddedSpan

/-- Match an actual grammar cut to a cut of the intended literal
decomposition, even with a nonempty fixed prefix and filler/suffix. -/
def paddedSpan (word : I → List A) (l r : List A) (xs : List I) (u v : ℕ)
    (hp : ∀ i ∈ xs, 0 < (word i).length)
    (hv : v ≤ l.length+(render word xs).length+r.length)
    (hs : ∃ j ∈ marks word l.length xs, u ≤ j ∧ j < v) :
    PaddedSpan word l r xs u v := by
  have hb : u < l.length+(render word xs).length := by
    obtain ⟨j,hj,hu,_⟩ := hs
    exact hu.trans_lt (marks_upper _ _ hp hj)
  have hr : l.length < v := by
    obtain ⟨j,hj,_,h'⟩ := hs
    exact (marks_lower _ _ hj).trans_lt h'
  refine ⟨Span.ofStart xs _ _ (Nat.min_le_right _ _) hp ?_,hb,hr,hv⟩
  obtain ⟨j,hj,hu,h'⟩ := hs
  change j ∈ (starts word l.length xs).toFinset at hj
  have hshift := starts_shift (word:=word) l.length 0 xs
  rw [Nat.add_zero] at hshift
  rw [List.mem_toFinset,hshift,List.mem_map] at hj
  obtain ⟨k,hk,hk'⟩ := hj
  have hmax := starts_upper word 0 xs hp hk
  exact ⟨k,hk,by omega,by omega⟩

namespace GrammarCut

variable {l r : List A} {xs ys : List I}

/-- A labelled subtree in the binary CFG, together with its literal span. -/
structure Data (G : BinaryCFG N A) (X : N) (word : I → List A)
    (l r : List A) (xs : List I) (Y : N) (u v : ℕ) where
  sub : Parse G Y
  context : ParseContext G Y X
  cut : PaddedSpan word l r xs u v
  original : (context.plug sub).yield = l ++ render word xs ++ r
  leftLength : context.prefixWord.length = u
  midLength : u + sub.yield.length = v

theorem Data.fragments {Y : N} {u v : ℕ} (c : Data G X word l r xs Y u v) :
    c.context.prefixWord=c.cut.beforeWord ∧ c.sub.yield=c.cut.insideWord ∧
      c.context.suffixWord=c.cut.afterWord := by
  have hh := c.original
  rw [c.context.plug_yield,c.cut.rendered] at hh
  have hm := c.midLength
  exact fragment_unique hh (c.leftLength.trans c.cut.before_length.symm)
    (by rw [c.cut.inside_length]; omega)

theorem Data.exchange {Y X' : N} {u v : ℕ}
    (c : Data G X word l r xs Y u v) (e : Data G X' word l r ys Y u v)
    (hw : (render word xs).length = (render word ys).length)
    (hl : c.cut.body.left = e.cut.body.left) (hr : c.cut.body.right = e.cut.body.right) :
    (c.context.plug e.sub).yield = l ++
      render word (c.cut.body.pre ++ piece c.cut.body.left ++ e.cut.body.mid ++
        piece c.cut.body.right ++ c.cut.body.post) ++ r := by
  obtain ⟨hp,_,hs⟩ := c.fragments
  obtain ⟨_,hm,_⟩ := e.fragments
  rw [c.context.plug_yield,hp,hm,hs,c.cut.splice e.cut hw hl hr]

/-- A balanced actual parse supplies the full-code inside block used by
the counting argument. The balance is not an additional hypothesis. -/
theorem exists_balanced (l r : List A) (xs : List I) (p : Parse G X)
    (h : p.yield = l ++ render word xs ++ r)
    (hp : ∀ i ∈ xs, 0 < (word i).length) (hn : 12 ≤ xs.length) :
    ∃ (Y : N) (u v : ℕ) (c : Data G X word l r xs Y u v),
      xs.length/4 ≤ c.cut.body.mid.length ∧
      xs.length/4 ≤ xs.length-c.cut.body.mid.length := by
  let m := marks word l.length xs
  have hc : m.card = xs.length := marks_card _ _ hp
  have hf : ∀ j ∈ m, j < p.yield.length := by
    intro j hj
    have h' := marks_upper _ _ hp hj
    rw [h]
    simp only [List.length_append]
    omega
  obtain ⟨Y,t,Γ,he,he',hl,hh⟩ := p.balanced_interchange_cut m (by omega) hf
  let u := Γ.prefixWord.length
  let v := u+t.yield.length
  have hv : v ≤ l.length+(render word xs).length+r.length := by
    have hh := congrArg List.length (h.symm.trans he')
    simp only [List.length_append] at hh
    dsimp only [u,v]
    omega
  have hmark : ∃ j ∈ m, u ≤ j ∧ j < v := by
    have ht : 0 < (intervalMarks m u t.yield.length).card := by
      dsimp only [u]
      omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp ht
    exact ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  let c := paddedSpan word l r xs u v hp hv hmark
  have ha := c.count hp
  have heq : v-u = t.yield.length := by dsimp only [v]; omega
  rw [heq] at ha
  have hr : (piece c.body.right).length ≤ 1 := by
    cases c.body.right with
    | none => exact Nat.zero_le _
    | some z => rcases z with ⟨i,n⟩; exact Nat.le_refl _
  change (intervalMarks m Γ.prefixWord.length t.yield.length).card = _ at ha
  refine ⟨Y,u,v,⟨t,Γ,c,he ▸ h,rfl,rfl⟩,?_⟩
  change xs.length/4 ≤ c.body.mid.length ∧ xs.length/4 ≤ xs.length-c.body.mid.length
  constructor <;> omega

end GrammarCut
end P11.FixedTyping.Interchange.Literal
