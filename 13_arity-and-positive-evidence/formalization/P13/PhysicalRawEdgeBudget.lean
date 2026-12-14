import P13.PhysicalRawEdgeOracle

/-! Data-independent polynomial debit for a complete physical raw
edge query. Only numeric dimensions of the table, encoded vertices
and tape bank remain in the bound, not the actual field values. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed.TransitionTape
open P11.Complexity.WorkTape.TwoTrack.Wide

private theorem wide_debit_le {C rows w p q a b i j u v : ℕ}
    (hp : p≤q) (ha : a≤b) (hi : i≤j) (hu : u≤v) :
    wideCellDebit C rows w p a u i≤wideCellDebit C rows w q b v j := by
  unfold wideCellDebit
  let W := 4*(C*rows)+3
  have hA : (2*a+1)*W≤(2*b+1)*W := Nat.mul_le_mul_right _ (by omega)
  have hU : (2*u+1)*W≤(2*v+1)*W := Nat.mul_le_mul_right _ (by omega)
  have hP : (p+2)*W≤(q+2)*W := Nat.mul_le_mul_right _ (by omega)
  change 6*W+1+((2*a+1)*W+1+((2*u+1)*W+1+(4*(C*rows)+i+7+(p+2)*W+3+(3*w+1)*W)))≤
    6*W+1+((2*b+1)*W+1+((2*v+1)*W+1+(4*(C*rows)+j+7+(q+2)*W+3+(3*w+1)*W)))
  omega

theorem letter_debit_le_scan {C rows n m w : ℕ} (p q : Fin n) (a : Fin m) :
    letterCallDebit C rows n m w p.val q.val a.val≤scanCallDebit C rows n m w := by
  let N := n*(m*w)
  let posP := (p.val*m+a.val)*w
  let posQ := (q.val*m+a.val)*w
  let W := 4*(C*rows)+3
  let T := wideCellDebit C rows w N m n (N+1)
  let A := 2*(4*(C*rows)+2)+3
  have hp : posP+w≤N := transition_cell_end p a
  have hq : posQ+w≤N := transition_cell_end q a
  have hP : wideCellDebit C rows w posP a.val p.val 0≤T :=
    wide_debit_le (by omega) a.isLt.le (Nat.zero_le _) p.isLt.le
  have hQ : wideCellDebit C rows w posQ a.val q.val (posP+w+1)≤T :=
    wide_debit_le (by omega) a.isLt.le (by omega) q.isLt.le
  have hStep : wideCellDebit C rows w posP a.val p.val 0+1+
      (2*W+1+wideCellDebit C rows w posQ a.val q.val (posP+w+1))+1+A≤scanStepDebit C rows n m w+1 := by
    change _≤(W+1)+1+(W+2)+1+(T+1+(2*W+1+T))+1+A+1
    omega
  have hTimes : scanStepDebit C rows n m w+1≤(m+1)*(scanStepDebit C rows n m w+1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  change wideCellDebit C rows w posP a.val p.val 0+1+
      (2*W+1+wideCellDebit C rows w posQ a.val q.val (posP+w+1))+1+A+1+(N+5+1+W)≤
    2+(m+1)*(scanStepDebit C rows n m w+1)+1+(N+5+1+W)
  omega

def ordinalDebitBound (C rows n m b : ℕ) : ℕ :=
  let W := 4*(C*rows)+3
  W+1+8*((4*vertexWidth n m b+2)*(4*(14*rows)+3)+1)*W

theorem ordinal_debit_le {C rows n m b : ℕ} (u : RunningFields n m b) :
    ordinalFieldDebit u C rows≤ordinalDebitBound C rows n m b := by
  let raw := (fieldsRank u).val-2
  let W := 4*(C*rows)+3
  let U := 4*(14*rows)+3
  have hRaw : raw≤vertexWidth n m b := (Nat.sub_le ..).trans (fieldsRank u).isLt.le
  have hA := diagnostic_model_debit n m b raw rows
  have hB : 4*raw+2≤4*vertexWidth n m b+2 := by omega
  have hC : (4*raw+2)*U≤(4*vertexWidth n m b+2)*U := Nat.mul_le_mul_right U hB
  have hE := Nat.mul_le_mul_left 8 (Nat.add_le_add_right hC 1)
  have hJ := Nat.mul_le_mul_right W (hA.trans hE)
  exact Nat.add_le_add_left hJ (W+1)

def rawEdgeGlobalDebit (C rows n m w b : ℕ) : ℕ :=
  4*(4*(C*rows)+4)+
    (2*ordinalDebitBound C rows n m b+40*(4*(C*rows)+3)+20+2*scanCallDebit C rows n m w)

private theorem raw_leaf_debit {C rows w n m b : ℕ} (L : RunningEdgeLayout C)
    (u v : Vertex (Fin n) (Fin m) b) (route : VertexRoute) :
    rawEdgeDebit L rows w u v route≤
      2*ordinalDebitBound C rows n m b+40*(4*(C*rows)+3)+20+2*scanCallDebit C rows n m w := by
  rcases u with _|(_|u) <;> rcases v with _|(_|v) <;> cases route <;>
    dsimp only [rawEdgeDebit] <;> try omega
  all_goals
    try have hU := ordinal_debit_le (C:=C) (rows:=rows) u
    try have hV := ordinal_debit_le (C:=C) (rows:=rows) v
    try have hLU := letter_debit_le_scan (C:=C) (rows:=rows) (w:=w) u.2.1.pair.1 u.2.1.pair.2 u.2.1.b
    try have hLV := letter_debit_le_scan (C:=C) (rows:=rows) (w:=w) v.2.1.pair.1 v.2.1.pair.2 v.2.1.a
    simp only [RunningEdgeLayout.bound,RunningEdgeLayout.cost,fieldValue,TerminalLeafDebit,
      RunningEdgeLayout.entryGate,RunningEdgeLayout.finishGate,guardRegisters,beginGuard,acceptGuard,
      TableQueryLayout.plan,parameterCopies,List.length_map,List.length_cons,List.length_nil]
    omega

theorem raw_edge_debit_le {C n m w b : ℕ} (L : RunningEdgeLayout C) (ws : List (Row C))
    (u v : Vertex (Fin n) (Fin m) b) :
    L.kindTree.debit ws (rawEdgeDebit L ws.length w u v)≤rawEdgeGlobalDebit C ws.length n m w b := by
  have hd := raw_leaf_debit (L:=L) (rows:=ws.length) (w:=w) u v .deny
  have he := raw_leaf_debit (L:=L) (rows:=ws.length) (w:=w) u v .entry
  have hf := raw_leaf_debit (L:=L) (rows:=ws.length) (w:=w) u v .finish
  have hi := raw_leaf_debit (L:=L) (rows:=ws.length) (w:=w) u v .inner
  simp only [RunningEdgeLayout.kindTree,kindGuards,GuardTree.debit,List.length_cons,List.length_nil,rawEdgeGlobalDebit]
  split_ifs <;> omega

end P13.Diagnostics.Indexed.PhysicalAdapter
