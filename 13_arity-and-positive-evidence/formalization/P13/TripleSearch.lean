import P13.Reduction

/-! Executable enumeration of all three ordered disjoint copies.
Only the cuts are searched here; normalization and metered time
bounds are deliberately separate contracts. -/
namespace P13.Search

variable {A : Type*}

def splits (w : List A) : List (List A × List A) :=
  (List.range (w.length+1)).map fun i => (w.take i,w.drop i)

theorem mem_splits {w l r : List A} : (l,r) ∈ splits w ↔ w=l++r := by
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := List.mem_map.mp h
    have hl := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    change w.take i=l at hl
    change w.drop i=r at hr
    rw [←hl,←hr,List.take_append_drop]
  · intro h
    subst w
    exact List.mem_map.mpr ⟨l.length,List.mem_range.mpr (by simp; omega),by
      rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,List.drop_left]⟩

structure Triple (A : Type*) where
  left : List A
  block : List A
  firstGap : List A
  secondGap : List A
  right : List A

def Triple.whole (r : Triple A) : List A :=
  r.left++r.block++r.firstGap++r.block++r.secondGap++r.block++r.right

private def third [DecidableEq A] (c : ℕ) (l z x rest : List A) : List (Triple A) :=
  (splits rest).filterMap fun (y,t) =>
    if t.take c=z then some ⟨l,z,x,y,t.drop c⟩ else none

private def second [DecidableEq A] (c : ℕ) (l z rest : List A) : List (Triple A) :=
  (splits rest).flatMap fun (x,t) =>
    if t.take c=z then third c l z x (t.drop c) else []

def triples [DecidableEq A] (c : ℕ) (w : List A) : List (Triple A) :=
  (splits w).flatMap fun (l,t) =>
    if (t.take c).length=c then second c l (t.take c) (t.drop c) else []

private theorem third_sound [DecidableEq A] (c : ℕ) (l z x rest : List A)
    {q : Triple A} (h : q ∈ third c l z x rest) :
    q.left=l ∧ q.block=z ∧ q.firstGap=x ∧ rest=q.secondGap++z++q.right := by
  obtain ⟨⟨y,t⟩,hS,hF⟩ := List.mem_filterMap.mp h
  simp only at hF
  split at hF
  · rename_i hZ
    injection hF with hQ
    subst q
    have hT := List.take_append_drop c t
    rw [hZ] at hT
    refine ⟨rfl,rfl,rfl,?_⟩
    calc
      rest = y++t := mem_splits.mp hS
      _ = y++(z++t.drop c) := congrArg (y++·) hT.symm
      _ = y++z++t.drop c := (List.append_assoc ..).symm
  · contradiction

private theorem second_sound [DecidableEq A] (c : ℕ) (l z rest : List A)
    {q : Triple A} (h : q ∈ second c l z rest) :
    q.left=l ∧ q.block=z ∧ rest=q.firstGap++z++q.secondGap++z++q.right := by
  obtain ⟨⟨x,t⟩,hS,hF⟩ := List.mem_flatMap.mp h
  simp only at hF
  split at hF
  · rename_i hZ
    obtain ⟨hL,hB,hX,hY⟩ := third_sound c l z x (t.drop c) hF
    have hT := List.take_append_drop c t
    rw [hZ,hY] at hT
    exact ⟨hL,hB,by simp only [mem_splits.mp hS,←hT,hX,List.append_assoc]⟩
  · simp at hF

theorem triples_sound [DecidableEq A] {c : ℕ} {w : List A} {q : Triple A}
    (h : q ∈ triples c w) : q.whole=w ∧ q.block.length=c := by
  obtain ⟨⟨l,t⟩,hS,hF⟩ := List.mem_flatMap.mp h
  simp only at hF
  split at hF
  · rename_i hC
    obtain ⟨hL,hB,hT⟩ := second_sound c l (t.take c) (t.drop c) hF
    have hPieces := List.take_append_drop c t
    rw [hT,←hB] at hPieces
    exact ⟨by simp only [Triple.whole,hL,mem_splits.mp hS,←hPieces,List.append_assoc],
      hB ▸ hC⟩
  · simp at hF

private theorem take_head {z w : List A} {c : ℕ} (h : z.length=c) :
    (z++w).take c=z := by
  rw [←h,List.take_append_of_le_length (Nat.le_refl _),List.take_length]

private theorem drop_head {z w : List A} {c : ℕ} (h : z.length=c) :
    (z++w).drop c=w := by rw [←h,List.drop_left]

theorem triples_complete [DecidableEq A] {c : ℕ} (q : Triple A) (hC : q.block.length=c) :
    q ∈ triples c q.whole := by
  apply List.mem_flatMap.mpr
  refine ⟨⟨q.left,q.block++(q.firstGap++(q.block++(q.secondGap++(q.block++q.right))))⟩,
    mem_splits.mpr (by simp only [Triple.whole,List.append_assoc]),?_⟩
  simp only [take_head hC,drop_head hC,hC,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨⟨q.firstGap,q.block++(q.secondGap++(q.block++q.right))⟩,
    mem_splits.mpr rfl,?_⟩
  simp only [take_head hC,drop_head hC,if_true]
  apply List.mem_filterMap.mpr
  refine ⟨⟨q.secondGap,q.block++q.right⟩,mem_splits.mpr rfl,?_⟩
  cases q
  simp [take_head hC,drop_head hC]

end P13.Search
