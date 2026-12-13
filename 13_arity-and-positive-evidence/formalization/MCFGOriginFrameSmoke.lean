import P13.CompletionLength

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


private def tree : Tree g .start := .node cross (Set.mem_univ _) kids

private def row := tree.originTape [] 0

example : row.map Prod.fst="aab#ccd".toList := by decide
example : row.map Prod.snd=[[0],[0],[1],[],[0],[0],[1]] := by decide

-- Two marked letters from the same child charge its shared
-- ancestor path just once; origins from two children charge both.
example : (markedAddresses row ({1,5} : Finset ℕ)).card=2 := by decide
example : (markedAddresses row ({1,2} : Finset ℕ)).card=3 := by decide
example : (markedAddresses row ({1,2} : Finset ℕ)).card≤2*tree.height :=
  tree.markedAddresses_card 0 _

private def selected : TreeFrame g .start .pair :=
  .node cross (Set.mem_univ _) kids 0 (.hole _)

-- The mark is at offset 2, where the right child's first component
-- sits between the left child's components. It does not mark the
-- left child addressed by this frame.
example : P13.MCFG.TreeFrame.AvoidsMark (kids 0).eval 2 (selected.tape 0) :=
  selected.avoids_mark_of_unmarked (kids 0) 0 ({2} : Finset ℕ) (by decide) 2 (by decide)

-- The child charges are disjoint even though the component yields
-- are interleaved. A repeated mark in the left child still pays once.
private def allMarked := markedAddresses row ({1,2,5} : Finset ℕ)
private def oneMarked := markedAddresses row ({2} : Finset ℕ)

example : (markedBelow allMarked []).card=3 := by decide
example : (markedBelow allMarked [0]).card=1 := by decide
example : (markedBelow oneMarked [0]).card=0 := by decide
example : 1 + (∑ j : Fin 2, (markedBelow allMarked ([]++[j.val])).card) ≤
    (markedBelow allMarked []).card :=
  markedBelow_children allMarked [] 2 (by decide)
example : (kids 0).height ≤ (selected.plug (kids 0)).height := selected.height_le_plug _
