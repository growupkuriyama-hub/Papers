import P11.TransitionReverseReach

namespace P11.GraphDFS.Smoke

private def rows (v : Bool) : List Bool := if v then [false,false] else []

-- The two parallel entries are scanned once each, yet the destination
-- is marked and emitted only once. The output also checks exit order.
private theorem concrete : Run rows ∅ [true] {true,false} [false,true] 15 := by
  have c : Run rows {true,false} (rows false) {true,false} [] 1 := by
    simp only [rows,Bool.false_eq_true,if_false]
    exact .stop _
  have s : Run rows {true,false} [false] {true,false} [] 3 :=
    .skip (by simp) (.stop _)
  have r : Run rows {true} (rows true) {true,false} [false] 9 := by
    have h : insert false ({true} : Finset Bool) = {true,false} := by decide
    simpa only [rows,if_true,h] using
      (Run.visit (s := ({true} : Finset Bool)) (p := false)
        (todo := [false]) (by decide) (show Run rows (insert false ({true} : Finset Bool)) (rows false) {true,false} [] 1 from by rw [h]; exact c) s)
  simpa using (Run.visit (s := (∅ : Finset Bool)) (p := true)
    (todo := []) (by simp) r (.stop _))

example : ∃ b ∈ [true], Relation.ReflTransGen (Arc rows) b false :=
  (concrete.reachable false).mp (by simp)

end P11.GraphDFS.Smoke
