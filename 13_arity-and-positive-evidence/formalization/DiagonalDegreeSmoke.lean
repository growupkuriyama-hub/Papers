import P13.DiagonalDegreeEight

open P11.FixedTyping P13.OriginalThickness P13.OneHole

private def Tiny : GeneralCFG Unit Unit := ⟨{()}, { ((),[.inl ()]) }⟩

-- Floor-one rule-use thickness, from an actual marked sentence.
example : RuleThickness Tiny 1 := by
  refine ⟨by decide,?_⟩
  intro r
  have hr : r.val=((),[.inl ()]) := Finset.mem_singleton.mp r.property
  have hp : Tiny.Parse r.val.2 [()] := by
    rw [hr]
    exact .letter .nil
  have hu : Uses Tiny r [.inr r.val.1] [()] :=
    (show Uses Tiny r [.inr r.val.1] ([()]:List Unit) from Uses.here hp (GeneralCFG.Parse.nil (G:=Tiny)))
  exact ⟨r.val.1,by simp [Tiny],_,hu,by decide⟩

#check @diagonal_representative_bound
#check @diagonal_evidence_rule_table
#check @diagonal_degree_eight_sum
#check @diagonal_degree_eleven
