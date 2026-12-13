import P13.MCFGOuterTape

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

private abbrev cross : Shape Char N fan .start :=
  ⟨2,fun _ => .pair,
    ⟨fun _ => [.inr ⟨0,0⟩,.inr ⟨1,0⟩,.inl '#',.inr ⟨0,1⟩,.inr ⟨1,1⟩],
      by intro; simp,List.Perm.cons _ (List.Perm.swap _ _ _)⟩⟩

private def leaf {X : N} (r : Shape Char N fan X) (h : r.rank=0) : Tree g X :=
  .node r (Set.mem_univ _) (fun i => Fin.elim0 (Fin.cast h i))

private def kids (i : Fin 2) : Tree g .pair :=
  if i=0 then leaf leftRule rfl else leaf rightRule rfl

private def env : TreeFrame g .start .pair :=
  .node cross (Set.mem_univ _) kids 0 (.hole _)

private def markedSpans : List (Span Char) :=
  (env.tape 0).map (TreeFrame.tapeSpan (kids 0).eval (leaf minimumPair rfl).eval)

-- The historically selected left child has two components. The
-- equally typed right child is expanded as fixed material, not holes.
example : markedSpans.filterMap Span.key? = [⟨[],0⟩,⟨[],1⟩] := by decide
example : (Span.render false markedSpans).toList="aab#ccd".toList := by decide
example : (Span.render true markedSpans).toList="xb#yd".toList := by decide
example : (Span.positions false 0 markedSpans).map Prod.fst=[0,2,3,4,6] := by decide
example : (Span.positions true 0 markedSpans).map Prod.fst=[0,1,2,3,4] := by decide

open P13.Completion

example : spelling (kids 0).eval (env.tape 0)=((env.plug (kids 0)).eval 0).val :=
  env.tape_spells _ _
