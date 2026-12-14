import P13.SparseLiteralTags
import P13.SparseBlockGrammar

open P11.FixedTyping P13.MCFG P13.MCFG.LiteralBlocks

#check tag_rule_blocks
#check tag_no_new_old_adjacency
#check BlockProgram.derives_exact
#check BlockProgram.block_marked

private def repeated : List (List (PackedSymbol Bool (fun _ : Fin 0 => 1))) :=
  let a : PosWord Bool := ⟨FreeMonoid.of true,by simp⟩
  [[Sum.inl a],[Sum.inl a]]

example : blockIds ((taggedRows 0 repeated).flatten)=[0,1] := rfl
