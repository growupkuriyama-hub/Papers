import P11.NullableCFGTable

/-! Executable span saturation for nullable binary CFGs, including
arbitrary unit cycles, nullable splits, and multiple starts. -/
namespace P11.FixedTyping.NullableBinaryCFG.RuleTable

open FreeMonoid P11.Saturation

variable {N A : Type*} [DecidableEq N] [DecidableEq A]

abbrev Boundary (w : List A) := Fin (w.length+1)
abbrev SpanCell (N : Type*) (w : List A) := N × Boundary w × Boundary w

def span (w : List A) (i j : Boundary w) : List A :=
  (w.drop i.val).take (j.val-i.val)

omit [DecidableEq A] in
private theorem span_diag (w : List A) (i : Boundary w) : span w i i = [] := by
  simp [span]

omit [DecidableEq A] in
private theorem span_concat (w : List A) (i k j : Boundary w)
    (hik : i ≤ k) (hkj : k ≤ j) : span w i k ++ span w k j = span w i j := by
  have hik' : i.val ≤ k.val := hik
  have hkj' : k.val ≤ j.val := hkj
  have h := List.take_append_drop (k.val-i.val) (span w i j)
  simp only [span, List.take_take, List.drop_take, List.drop_drop] at h ⊢
  rw [Nat.min_eq_left (by omega : k.val-i.val ≤ j.val-i.val),
    show j.val-i.val-(k.val-i.val)=j.val-k.val by omega,
    show i.val+(k.val-i.val)=k.val by omega] at h
  exact h

private def nullClause (w : List A) (b : N × Boundary w) : Clause (SpanCell N w) :=
  ((b.1,b.2,b.2), ∅)

private def lexicalClause (w : List A) (b : (N × A) × (Boundary w × Boundary w)) :
    Clause (SpanCell N w) := ((b.1.1,b.2.1,b.2.2), ∅)

private def unitClause (w : List A) (b : (N × N) × (Boundary w × Boundary w)) :
    Clause (SpanCell N w) := ((b.1.1,b.2.1,b.2.2), {(b.1.2,b.2.1,b.2.2)})

private def forkClause (w : List A) (b : (N × N × N) × (Boundary w × Boundary w × Boundary w)) :
    Clause (SpanCell N w) :=
  ((b.1.1,b.2.1,b.2.2.2), {(b.1.2.1,b.2.1,b.2.2.1), (b.1.2.2,b.2.2.1,b.2.2.2)})

variable (R : RuleTable N A) (w : List A)

def nullClauses : Finset (Clause (SpanCell N w)) :=
  (R.empty ×ˢ (Finset.univ : Finset (Boundary w))).image (nullClause w)

def lexicalClauses : Finset (Clause (SpanCell N w)) :=
  ((R.letter ×ˢ (Finset.univ : Finset (Boundary w × Boundary w))).filter
    (fun p => p.2.1.val+1=p.2.2.val ∧ span w p.2.1 p.2.2=[p.1.2])).image (lexicalClause w)

def unitClauses : Finset (Clause (SpanCell N w)) :=
  ((R.unit ×ˢ (Finset.univ : Finset (Boundary w × Boundary w))).filter
    (fun p => p.2.1≤p.2.2)).image (unitClause w)

def forkClauses : Finset (Clause (SpanCell N w)) :=
  ((R.pair ×ˢ (Finset.univ : Finset (Boundary w × Boundary w × Boundary w))).filter
    (fun p => p.2.1≤p.2.2.1 ∧ p.2.2.1≤p.2.2.2)).image (forkClause w)

def spanClauses : Finset (Clause (SpanCell N w)) :=
  (R.nullClauses w ∪ R.lexicalClauses w) ∪ (R.unitClauses w ∪ R.forkClauses w)

private theorem spanDerivable_sound {x : SpanCell N w} (h : Derivable (R.spanClauses w) x) :
    ∃ p : R.raw.Parse x.1, p.yield = span w x.2.1 x.2.2 := by
  induction h with
  | rule q hq _ ih =>
    rcases Finset.mem_union.mp hq with hc | hc
    · rcases Finset.mem_union.mp hc with h | h
      · unfold nullClauses at h
        obtain ⟨⟨X,i⟩, hm, rfl⟩ := Finset.mem_image.mp h
        exact ⟨.empty (Finset.mem_product.mp hm).1, (span_diag w i).symm⟩
      · unfold lexicalClauses at h
        obtain ⟨⟨⟨X,a⟩,i,j⟩,hm,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hp,_,hword⟩ := Finset.mem_filter.mp hm
        exact ⟨.leaf (Finset.mem_product.mp hp).1, hword.symm⟩
    · rcases Finset.mem_union.mp hc with h | h
      · unfold unitClauses at h
        obtain ⟨⟨⟨X,Y⟩,i,j⟩,hm,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hr,_⟩ := Finset.mem_filter.mp hm
        obtain ⟨p,hp⟩ := ih (Y,i,j) (by simp [unitClause])
        exact ⟨.unit (Finset.mem_product.mp hr).1 p,hp⟩
      · unfold forkClauses at h
        obtain ⟨⟨⟨X,Y,Z⟩,i,k,j⟩,hm,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hr,hik,hkj⟩ := Finset.mem_filter.mp hm
        obtain ⟨p,hp⟩ := ih (Y,i,k) (by simp [forkClause])
        obtain ⟨q,hq⟩ := ih (Z,k,j) (by simp [forkClause])
        exact ⟨.fork (Finset.mem_product.mp hr).1 p q,
          by simp only [forkClause, Parse.yield, hp, hq, span_concat w i k j hik hkj]⟩

private def leftBound {u v z : List A} {w : List A} (h : w=u++v++z) : Boundary w :=
  ⟨u.length, by rw [h]; simp; omega⟩

private def rightBound {u v z : List A} {w : List A} (h : w=u++v++z) : Boundary w :=
  ⟨u.length+v.length, by rw [h]; simp; omega⟩

omit [DecidableEq A] in
private theorem clip_exact {u v z : List A} {w : List A} (h : w=u++v++z) :
    span w (leftBound h) (rightBound h) = v := by
  simp only [span,leftBound,rightBound,Nat.add_sub_cancel_left]
  rw [h,List.append_assoc,List.drop_left,List.take_left]

private theorem spanDerivable_complete {X : N} (p : R.raw.Parse X) (u z : List A)
    (h : w=u++p.yield++z) :
    Derivable (R.spanClauses w) (X,leftBound h,rightBound h) := by
  induction p generalizing u z with
  | @empty X hX =>
    let i := leftBound h
    have he : rightBound h = i := rfl
    rw [he]
    exact .rule (nullClause w (X,i)) (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(X,i),Finset.mem_product.mpr ⟨hX,Finset.mem_univ _⟩,rfl⟩)))
      (fun y hy => (Finset.not_mem_empty y hy).elim)
  | @leaf X a hX =>
    let i := leftBound h
    let j := rightBound h
    let b := ((X,a),i,j)
    have hb : b ∈ (R.letter ×ˢ Finset.univ).filter
        (fun p : (N×A) × (Boundary w×Boundary w) =>
          p.2.1.val+1=p.2.2.val ∧ span w p.2.1 p.2.2=[p.1.2]) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX,Finset.mem_univ _⟩,rfl,clip_exact h⟩
    exact .rule (lexicalClause w b) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨b,hb,rfl⟩))) (fun y hy => (Finset.not_mem_empty y hy).elim)
  | @unit X Y hr p ih =>
    let i := leftBound h
    let j := rightBound h
    let b := ((X,Y),i,j)
    have hij : i ≤ j := by change u.length ≤ u.length+p.yield.length; omega
    have hb : b ∈ (R.unit ×ˢ Finset.univ).filter
        (fun p : (N×N) × (Boundary w×Boundary w) => p.2.1≤p.2.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,Finset.mem_univ _⟩,hij⟩
    apply Derivable.rule (unitClause w b) (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩)))
    intro v hv
    have hv' : v = (Y,i,j) := Finset.mem_singleton.mp hv
    subst v
    exact ih u z h
  | @fork X Y Z hr p q ihp ihq =>
    have hp : w=u++p.yield++(q.yield++z) := by simpa [Parse.yield,List.append_assoc] using h
    have hq : w=(u++p.yield)++q.yield++z := by simpa [Parse.yield,List.append_assoc] using h
    let i := leftBound h
    let k := rightBound hp
    let j := rightBound h
    let b := ((X,Y,Z),i,k,j)
    have hik : i ≤ k := by
      change u.length ≤ u.length+p.yield.length
      omega
    have hkj : k ≤ j := by
      change u.length+p.yield.length ≤ u.length+(p.yield++q.yield).length
      simp only [List.length_append]
      omega
    have hb : b ∈ (R.pair ×ˢ Finset.univ).filter
        (fun p : (N×N×N) × (Boundary w×Boundary w×Boundary w) =>
          p.2.1≤p.2.2.1 ∧ p.2.2.1≤p.2.2.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,Finset.mem_univ _⟩,hik,hkj⟩
    apply Derivable.rule (forkClause w b) (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩)))
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ihp u (q.yield++z) hp
    · have hv' : v = (Z,k,j) := Finset.mem_singleton.mp hv
      subst v
      have hk : leftBound hq = k := by
        apply Fin.ext
        simp [leftBound, rightBound, k]
      have hj : rightBound hq = j := by
        apply Fin.ext
        simp [rightBound, j, Parse.yield, Nat.add_assoc]
      simpa only [hk,hj] using ihq (u++p.yield) z hq

private def last (w : List A) : Boundary w := ⟨w.length,Nat.lt_succ_self _⟩

def spanFinals : Finset (SpanCell N w) :=
  R.initial.image (fun X => (X,0,last w))

variable [Fintype N]

/-- No membership oracle and no promise of grammar reduction is used. -/
def acceptsWord : Bool := Saturation.accepts (R.spanClauses w) Finset.univ (R.spanFinals w)

theorem acceptsWord_spec : R.acceptsWord w = true ↔ ofList w ∈ R.raw.lang := by
  rw [acceptsWord, Saturation.accepts_spec _ _ _ (fun _ _ => Finset.mem_univ _)]
  constructor
  · rintro ⟨c,hc,hdl⟩
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨p,hp⟩ := R.spanDerivable_sound w hdl
    exact ⟨X,hX,p,by simp [hp,span,last]⟩
  · rintro ⟨X,hX,p,hp⟩
    have h : w=[]++p.yield++[] := by simpa using (ofList.injective hp).symm
    have hL : leftBound h = 0 := Fin.ext rfl
    have hR : rightBound h = last w := Fin.ext (by simp [rightBound,last,ofList.injective hp])
    exact ⟨(X,0,last w),Finset.mem_image.mpr ⟨X,hX,rfl⟩,
      by simpa only [hL,hR] using R.spanDerivable_complete w p [] [] h⟩


omit [Fintype N] in
/-- An explicit polynomial bound on the enumerated clauses. Before
deduplication, every candidate is a rule and at most three boundary
indices. -/
theorem spanClauses_card :
    (R.spanClauses w).card ≤
      R.empty.card*(w.length+1) + R.letter.card*(w.length+1)^2 +
      (R.unit.card*(w.length+1)^2 + R.pair.card*(w.length+1)^3) := by
  have he : (R.nullClauses w).card ≤ R.empty.card*(w.length+1) := by
    apply Finset.card_image_le.trans
    simp
  have hl : (R.lexicalClauses w).card ≤ R.letter.card*(w.length+1)^2 := by
    apply Finset.card_image_le.trans
    apply (Finset.card_filter_le _ _).trans
    simp [Fintype.card_prod,pow_two]
  have hu : (R.unitClauses w).card ≤ R.unit.card*(w.length+1)^2 := by
    apply Finset.card_image_le.trans
    apply (Finset.card_filter_le _ _).trans
    simp [Fintype.card_prod,pow_two]
  have hp : (R.forkClauses w).card ≤ R.pair.card*(w.length+1)^3 := by
    apply Finset.card_image_le.trans
    apply (Finset.card_filter_le _ _).trans
    simp [Fintype.card_prod,pow_succ,Nat.mul_assoc]
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add he hl))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hu hp))

omit [DecidableEq N] [DecidableEq A] in
theorem spanCells_card : Fintype.card (SpanCell N w) = Fintype.card N*(w.length+1)^2 := by
  simp [SpanCell,Fintype.card_prod,pow_two]

end P11.FixedTyping.NullableBinaryCFG.RuleTable
