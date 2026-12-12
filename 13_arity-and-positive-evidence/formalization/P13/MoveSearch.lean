import P13.TripleSearch

/-! Executable search for a single decreasing move. The caller supplies
a computable selector on the finite set of block spellings. Wrong
selector outputs (names of a different word) are discarded. -/
namespace P13.Search

open P11.FixedTyping

variable {A : Type*}

private def Triple.put (q : Triple A) (D : LoopCut A) (i j : ℕ) : Word A :=
  FreeMonoid.ofList q.left *
    (D.z i*FreeMonoid.ofList q.firstGap*D.z j*FreeMonoid.ofList q.secondGap*D.z 1) *
    FreeMonoid.ofList q.right

private theorem put_original {q : Triple A} {D : LoopCut A}
    (h : q.block=(D.z 1).toList) :
    q.put D 1 1=FreeMonoid.ofList q.whole := by
  apply FreeMonoid.toList.injective
  simp only [Triple.put,Triple.whole,h,FreeMonoid.toList_mul,FreeMonoid.toList_ofList,List.append_assoc]

def chosen (c : ℕ) (choose : List A → Option (LoopCut A)) : Set (LoopCut A) :=
  {D | choose (D.z 1).toList=some D ∧ (D.z 1).length=c}

def candidates [DecidableEq A] (c : ℕ) (choose : List A → Option (LoopCut A))
    (w : List A) : List (Word A) :=
  (triples c w).flatMap fun q =>
    match choose q.block with
    | none => []
    | some D => if q.block=(D.z 1).toList then [q.put D 2 0,q.put D 0 2] else []

theorem candidates_sound [DecidableEq A] (c : ℕ) (choose : List A → Option (LoopCut A))
    {w : List A} {y : Word A} (h : y ∈ candidates c choose w) :
    Elementary (chosen c choose) (FreeMonoid.ofList w) y := by
  obtain ⟨q,hq,hQ⟩ := List.mem_flatMap.mp h
  obtain ⟨hW,hLen⟩ := triples_sound hq
  cases hCh : choose q.block with
  | none => simp [hCh] at hQ
  | some D =>
    simp only [hCh] at hQ
    split at hQ
    · rename_i hf
      have he := (put_original hf).trans (congrArg FreeMonoid.ofList hW)
      have hD : D ∈ chosen c choose := ⟨hf ▸ hCh,by simpa only [hf] using hLen⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · rw [←he]
        exact Elementary.forward D hD (FreeMonoid.ofList q.firstGap)
          (FreeMonoid.ofList q.secondGap) (FreeMonoid.ofList q.left) (FreeMonoid.ofList q.right)
      · rw [←he]
        exact Elementary.backward D hD (FreeMonoid.ofList q.firstGap)
          (FreeMonoid.ofList q.secondGap) (FreeMonoid.ofList q.left) (FreeMonoid.ofList q.right)
    · simp at hQ

private theorem two_choices [DecidableEq A] (c : ℕ) (choose : List A → Option (LoopCut A))
    (D : LoopCut A) (hD : D ∈ chosen c choose) (X Y l r : Word A) :
    let q : Triple A := ⟨l.toList,(D.z 1).toList,X.toList,Y.toList,r.toList⟩
    q.put D 2 0 ∈ candidates c choose q.whole ∧
      q.put D 0 2 ∈ candidates c choose q.whole := by
  intro q
  have hq : q ∈ triples c q.whole := triples_complete q hD.2
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨q,hq,?_⟩
    have hc : choose q.block=some D := hD.1
    have he : q.block=(D.z 1).toList := rfl
    change _ ∈ (match choose q.block with
      | none => []
      | some D => if q.block = (D.z 1).toList then [q.put D 2 0, q.put D 0 2] else [])
    rw [hc]
    simp [he]
  · apply List.mem_flatMap.mpr
    refine ⟨q,hq,?_⟩
    have hc : choose q.block=some D := hD.1
    have he : q.block=(D.z 1).toList := rfl
    change _ ∈ (match choose q.block with
      | none => []
      | some D => if q.block = (D.z 1).toList then [q.put D 2 0, q.put D 0 2] else [])
    rw [hc]
    simp [he]

theorem candidates_complete [DecidableEq A] (c : ℕ) (choose : List A → Option (LoopCut A))
    {x y : Word A} (h : Elementary (chosen c choose) x y) :
    y ∈ candidates c choose x.toList := by
  cases h with
  | forward D hD X Y l r =>
    simpa only [Triple.put,Triple.whole,FreeMonoid.ofList_toList,FreeMonoid.toList_mul,List.append_assoc]
      using (two_choices c choose D hD X Y l r).1
  | backward D hD X Y l r =>
    simpa only [Triple.put,Triple.whole,FreeMonoid.ofList_toList,FreeMonoid.toList_mul,List.append_assoc]
      using (two_choices c choose D hD X Y l r).2

def firstMove [LinearOrder A] (c : ℕ) (choose : List A → Option (LoopCut A))
    (w : List A) : Option (Word A) :=
  (candidates c choose w).find? fun y => decide (List.Lex (· < ·) y.toList w)

theorem firstMove_sound [LinearOrder A] (c : ℕ) (choose : List A → Option (LoopCut A))
    {w : List A} {y : Word A} (h : firstMove c choose w=some y) :
    Decreasing (chosen c choose) (FreeMonoid.ofList w) y := by
  obtain ⟨hLex,pre,post,hL,_⟩ := List.find?_eq_some_iff_append.mp h
  have hy : y ∈ candidates c choose w := by rw [hL]; simp
  refine ⟨candidates_sound c choose hy, ?_⟩
  change List.Lex (· < ·) y.toList w
  exact of_decide_eq_true hLex

theorem firstMove_none_iff [LinearOrder A] (c : ℕ) (choose : List A → Option (LoopCut A))
    (x : Word A) :
    firstMove c choose x.toList=none ↔ ∀ y, ¬ Decreasing (chosen c choose) x y := by
  rw [firstMove,List.find?_eq_none]
  simp only [decide_eq_true_eq]
  constructor
  · intro h y hy
    exact h _ (candidates_complete c choose hy.1) hy.2
  · intro h y hy hlt
    have he := candidates_sound c choose hy
    rw [FreeMonoid.ofList_toList] at he
    exact h y ⟨he,hlt⟩

end P13.Search
