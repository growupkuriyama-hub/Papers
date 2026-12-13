import P13.CompletionTouchedCatalogue

/-! The same catalogue used to collect copies determines their
original tested-slot occurrences. No guess or extra condition
about the order of component labels is needed. -/
namespace P13.Completion

open P11.FixedTyping P13.MCFG.Record
variable {A S T : Type*} {d h : ℕ} {x : Tuple A d}

inductive HeadAssignment (b : Tuple A h) (lift : Fin h → ℕ) :
    List (TouchedRun x) → List (Fin h) → Prop
  | nil : HeadAssignment b lift [] []
  | cons {r rs i is} : b i=r.block → lift i≤r.extra+1 →
      HeadAssignment b lift rs is → HeadAssignment b lift (r::rs) (i::is)

theorem HeadAssignment.split {b : Tuple A h} {lift : Fin h → ℕ}
    (p q : List (TouchedRun x)) {is : List (Fin h)} (H : HeadAssignment b lift (p++q) is) :
    ∃ i j, is=i++j ∧ HeadAssignment b lift p i ∧ HeadAssignment b lift q j := by
  induction p generalizing is with
  | nil => exact ⟨[],is,rfl,.nil,H⟩
  | cons r rs ih =>
    cases H with
    | @cons _ _ i is h₁ h₂ hTail =>
      obtain ⟨is₁,is₂,he,hx,hy⟩ := ih hTail
      exact ⟨i::is₁,is₂,congrArg (i::·) he,.cons h₁ h₂ hx,hy⟩

private theorem HeadAssignment.single {b : Tuple A h} {lift : Fin h → ℕ}
    {r : TouchedRun x} {is : List (Fin h)} (H : HeadAssignment b lift [r] is) :
    ∃ i, is=[i] ∧ b i=r.block ∧ lift i≤r.extra+1 := by
  cases H with
  | @cons _ _ i is h₁ h₂ hTail =>
    cases hTail
    exact ⟨i,rfl,h₁,h₂⟩

theorem HeadAssignment.ofFn {b : Tuple A h} {lift : Fin h → ℕ} {n : ℕ}
    (r : Fin n → TouchedRun x) (i : Fin n → Fin h)
    (hb : ∀ j, b (i j)=(r j).block) (hl : ∀ j, lift (i j)≤(r j).extra+1) :
    HeadAssignment b lift (List.ofFn r) (List.ofFn i) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (hb 0) (hl 0) (ih (fun j => r j.succ) (fun j => i j.succ)
      (fun j => hb j.succ) (fun j => hl j.succ))

private theorem textIds_nil {n : ℕ} (w : Word A) :
    headIds (textTokens (h:=n) w)=[] := by
  have go : ∀ cs : List A, headIds (cs.map (Token.letter : A → Token A n))=[] := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => exact ih
  exact go w.toList

private theorem headIds_cast {b : Tuple A h} {lift : Fin h → ℕ}
    {p q : MarkedPiece A} (he : p=q) (O : OpenPiece b lift p) :
    headIds (he ▸ O : OpenPiece b lift q).tokens=headIds O.tokens := by
  cases he
  rfl

theorem PieceTape.opened {p : MarkedPiece A} (P : PieceTape x p)
    {b : Tuple A h} {lift : Fin h → ℕ} {is : List (Fin h)} (H : HeadAssignment b lift P.selected is) :
    ∃ O : OpenPiece b lift p, headIds O.tokens=is := by
  cases P with
  | fixed w =>
    cases H
    exact ⟨.keep _,textIds_nil _⟩
  | @run a e l r he t =>
    by_cases hz : headIds r=[]
    · simp only [selected,hz,dif_pos] at H
      cases H
      exact ⟨.keep _,textIds_nil _⟩
    · simp only [selected,hz,dif_neg] at H
      obtain ⟨i,rfl,hb,hl⟩ := H.single
      let O : OpenPiece b lift (.run (b i) e) := .head i e hl
      have eq : MarkedPiece.run (b i) e=MarkedPiece.run a e := congrArg (fun u => MarkedPiece.run u e) hb
      refine ⟨eq ▸ O,?_⟩
      rw [headIds_cast]
      change i::headIds (textTokens ((b i).val^(e+5-lift i)))=[i]
      rw [textIds_nil]

theorem PiecesTape.opened {ps : List (MarkedPiece A)} (P : PiecesTape x ps)
    {b : Tuple A h} {lift : Fin h → ℕ} {is : List (Fin h)} (H : HeadAssignment b lift P.selected is) :
    ∃ O : OpenPieces b lift ps, headIds O.tokens=is := by
  induction P generalizing is with
  | nil =>
    cases H
    exact ⟨.nil,rfl⟩
  | cons p ps ih =>
    obtain ⟨u,v,rfl,hx,hy⟩ := HeadAssignment.split p.selected ps.selected H
    obtain ⟨p',hp⟩ := p.opened hx
    obtain ⟨ps',hps⟩ := ih hy
    exact ⟨.cons p' ps',by rw [OpenPieces.tokens,headIds_append,hp,hps]⟩

theorem SegmentsTape.opened {ps : List (MarkedSegment A T)} (P : SegmentsTape x ps)
    {b : Tuple A h} {lift : Fin h → ℕ} {is : List (Fin h)} (H : HeadAssignment b lift P.selected is) :
    ∃ O : OpenSegments b lift ps, headIds (O.recipe.flatMap Segment.tokens)=is := by
  induction P generalizing is with
  | nil =>
    cases H
    exact ⟨.nil,rfl⟩
  | letter p ps ih =>
    obtain ⟨op,hop⟩ := ih H
    exact ⟨.letter _ op,hop⟩
  | slot p ps ih =>
    obtain ⟨u,v,rfl,hx,hy⟩ := HeadAssignment.split p.selected ps.selected H
    obtain ⟨op,hop⟩ := p.opened hx
    obtain ⟨ops,hops⟩ := ih hy
    exact ⟨.slot _ op ops,by rw [OpenSegments.recipe,List.flatMap_cons,headIds_append]; exact congrArg₂ List.append hop hops⟩

/-- This tuple preserves the block order of the actual selected
runs, with one coordinate per position even for equal blocks. -/
def catalogueBlocks (rs : List (TouchedRun x)) : Tuple A rs.length :=
  fun i => (rs.get i).block

theorem catalogue_assignment (rs : List (TouchedRun x)) (lift : Fin rs.length → ℕ)
    (fit : ∀ i, lift i≤(rs.get i).extra+1) :
    HeadAssignment (catalogueBlocks rs) lift rs (List.finRange rs.length) := by
  have H := HeadAssignment.ofFn (b:=catalogueBlocks rs) (lift:=lift) rs.get (id : Fin rs.length → Fin rs.length) (fun _ => rfl) fit
  simpa only [List.ofFn_get,List.ofFn_id] using H

section
variable [Semigroup S] [Semigroup T]

theorem SegmentsTape.catalogue_occurs {ps : List (MarkedSegment A T)} (P : SegmentsTape x ps)
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ) (ok : ∀ z∈ps, z.OK s t D)
    {n : ℕ} (arity : P.selected.length=n+1)
    {b : Tuple A (n+1)} {lift : Fin (n+1) → ℕ}
    (hNames : ∀ i, b i=(P.selected.get (Fin.cast arity.symm i)).block)
    (fit : ∀ i, lift i≤(P.selected.get (Fin.cast arity.symm i)).extra+1) :
    Nonempty (Occurrence t (ps.map MarkedSegment.atom) (markedWord ps) (heads b lift)) := by
  have H := HeadAssignment.ofFn (fun i : Fin (n+1) => P.selected.get (Fin.cast arity.symm i))
    (id : Fin (n+1) → Fin (n+1)) hNames fit
  have eq : List.ofFn (fun i : Fin (n+1) => P.selected.get (Fin.cast arity.symm i))=P.selected := by
    apply List.ext_getElem (by simp [arity])
    intro i hi hj
    rw [List.getElem_ofFn]
    rfl
  rw [eq,List.ofFn_id] at H
  obtain ⟨op,hop⟩ := P.opened H
  exact op.checked_occurrence s t D ok hop

end
end P13.Completion
