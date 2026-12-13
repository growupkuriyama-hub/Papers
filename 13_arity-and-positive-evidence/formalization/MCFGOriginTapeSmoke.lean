import P13.MCFGOriginTape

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
