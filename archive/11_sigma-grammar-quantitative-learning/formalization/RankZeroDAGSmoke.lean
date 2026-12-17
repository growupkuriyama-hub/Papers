import P11.RankZeroDAG

open P11.GroundTrees P11.GroundTrees.RankZeroDAG

private def a : Tree := .node 0 []
private def dup : Template := .node 1 (.cons (.ref 0) (.cons (.ref 0) .nil))
private def y : Tree := .node 1 [a, a]

example : Template.cost dup = 1 := rfl
example : Template.eval (fun _ => a) dup = y := rfl
example : dagSize y = 2 := by decide

private theorem program : Program 1 [] [y, a] 2 2 := by
  apply Program.step (l := 1) (c := 1) (.node 0 .nil) (fun _ => a)
  · simp [Template.refs, Templates.refs]
  · decide
  · apply Program.step (l := 0) (c := 0) dup (fun _ => a)
    · intro i hi; exact List.mem_cons_self
    · decide
    · exact Program.nil _

example : dagSize y ≤ 2 * 1 * 1 :=
  observation_bound program (by simp) (by decide)
