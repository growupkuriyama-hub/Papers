import P13.MCFGStretchCount

open P13 P13.MCFG P11.FixedTyping

private inductive N | start | pair

private abbrev fan : N → ℕ
  | .start => 1
  | .pair => 2

private def productive (X : N) : 0<fan X := by cases X <;> decide

private abbrev g : Grammar Char N := ⟨fan,productive,fun _ => Set.univ⟩

private abbrev leftRule : Shape Char N fan .pair :=
  ⟨0,Fin.elim0,⟨fun i => if i=0 then [.inl 'a',.inl 'a'] else [.inl 'c',.inl 'c'],
    by intro i; by_cases h : i=0 <;> simp [h],.refl _⟩⟩

private abbrev rightRule : Shape Char N fan .pair :=
  ⟨0,Fin.elim0,⟨fun i => if i=0 then [.inl 'b'] else [.inl 'd'],
    by intro i; by_cases h : i=0 <;> simp [h],.refl _⟩⟩

private abbrev minimumPair : Shape Char N fan .pair :=
  ⟨0,Fin.elim0,⟨fun i => if i=0 then [.inl 'x'] else [.inl 'y'],
    by intro i; by_cases h : i=0 <;> simp [h],.refl _⟩⟩

private abbrev minimumStart : Shape Char N fan .start :=
  ⟨0,Fin.elim0,⟨fun _ => [.inl 'z'],by intro; simp,.refl _⟩⟩

private abbrev cross : Shape Char N fan .start :=
  ⟨2,fun _ => .pair,
    ⟨fun _ => [.inr ⟨0,0⟩,.inr ⟨1,0⟩,.inl '#',.inr ⟨0,1⟩,.inr ⟨1,1⟩],
      by intro; simp,List.Perm.cons _ (List.Perm.swap _ _ _)⟩⟩

private def leaf {X : N} (r : Shape Char N fan X) (h : r.rank=0) : Tree g X :=
  .node r (Set.mem_univ _) (fun i => Fin.elim0 (Fin.cast h i))

private def minimum : ∀ X, Tree g X
  | .start => leaf minimumStart rfl
  | .pair => leaf minimumPair rfl

private theorem fan_le_weight {X : N} (t : Tree g X) :
    fan X≤t.weight := by
  have hs (i : Fin (fan X)) : 1≤(t.eval i).val.length :=
    Nat.pos_of_ne_zero (fun h => (t.eval i).property (FreeMonoid.length_eq_zero.mp h))
  change _ ≤ (List.ofFn fun i => (t.eval i).val.length).sum
  rw [List.sum_ofFn]
  calc
    fan X = ∑ _ : Fin (fan X), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hs i)

private def plan : ShortPlan g where
  tree := minimum
  least X t := by
    have h := fan_le_weight t
    cases X <;> exact h

private def originalChild (i : Fin 2) : Tree g .pair :=
  if i=0 then leaf leftRule rfl else leaf rightRule rfl

private def original : Tree g .start :=
  .node cross (Set.mem_univ _) originalChild

private def reset : Overlay g .start :=
  Overlay.node (G:=g) cross (Set.mem_univ _) (fun _ => Overlay.fixed N.pair)

private def aligned : Overlay.Aligned g original reset :=
  @Overlay.Aligned.branch Char N g N.start cross (Set.mem_univ cross) originalChild
    (fun _ => Overlay.fixed N.pair) (fun i => Overlay.Aligned.replaced (originalChild i))

private def spans := aligned.compile plan [] 0

example : (Span.render false spans).toList="aab#ccd".toList := by decide
example : (Span.render true spans).toList="xx#yy".toList := by decide
example : spanMass spans=4 := by decide

-- Left and right components interleave. The following offsets
-- recover each span in the original word, then in the reset word.
example : (Span.positions false 0 spans).map Prod.fst = [0,2,3,4,6] := by decide
example : (Span.positions true 0 spans).map Prod.fst = [0,1,2,3,4] := by decide

example : spans.filterMap Span.key? =
    [⟨[0],0⟩,⟨[1],0⟩,⟨[0],1⟩,⟨[1],1⟩] := by decide

example : Chunk.oldCount (Chunk.group spans)=1 := by decide
example : Chunk.newCount (Chunk.group spans)=4 := by decide
example : (Chunk.render true (Chunk.group spans)).toList="xx#yy".toList := by decide
