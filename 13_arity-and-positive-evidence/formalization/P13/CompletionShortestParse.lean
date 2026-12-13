import P13.CompletionSlotNFA
import P13.MCFGPostorder

/-! Transfer the actual minimal parse of a shortest completion
to the linear-state NFA, with no assumption about its slot cuts. -/
namespace P13.Completion
open P11.FixedTyping P13.MCFG

variable {A N V : Type*} [Semigroup V] [Fintype V] [Fintype N] {G : Grammar A N}

/-- The explicit root run is over one component. The tie-break
minimizes the number of nodes for this specific shortest word. -/
theorem shortest_parse_height {start : N} (h : G.fan start=1)
    (t : PosWord A →ₙ* V) (p : List (Atom A V)) (w : Word A)
    (good : G.Good) (f : ℕ) (hFan : ∀ X, G.fan X≤f)
    (hW : Shortest t (G.positiveLanguage start h) p w) :
    ∃ tree : Tree G start, (tree.eval (Fin.cast h.symm 0)).val=w ∧
      tree.height≤Fintype.card N*(1+p.length*(Fintype.card V+1))^(2*f) := by
  classical
  let i := Fin.cast h.symm (0 : Fin 1)
  have hi (j : Fin (G.fan start)) : j=i := by
    apply Fin.ext
    have hj : j.val<1 := j.isLt.trans_le h.le
    change j.val=0
    omega
  let candidate (n : ℕ) := ∃ b : Tree G start, (b.eval i).val=w ∧ b.nodes=n
  have feasible : ∃ n, candidate n := by
    obtain ⟨b,hb⟩ := hW.2.1
    exact ⟨b.nodes,b,hb,rfl⟩
  obtain ⟨tree,hw,hn⟩ := Nat.find_spec feasible
  have hWeight (b : Tree G start) : b.weight=(b.eval i).val.length := by
    change (List.ofFn fun j => (b.eval j).val.length).sum=_
    rw [List.sum_ofFn]
    have hSum := Finset.sum_congr rfl (fun j (_ : j∈Finset.univ) =>
      congrArg (fun z => (b.eval z).val.length) (hi j))
    have hc : Fintype.card (Fin (G.fan start))=1 := (Fintype.card_fin _).trans h
    rw [Finset.sum_const,Finset.card_univ,hc,one_nsmul] at hSum
    exact hSum
  let root : Fin (G.fan start) → SlotNFA.State p × SlotNFA.State p :=
    fun _ => (SlotNFA.start p,SlotNFA.final p)
  let edge := SlotNFA.edge t p
  have hRun (j : Fin (G.fan start)) : Path edge (root j).1 (tree.eval j).val.toList (root j).2 := by
    rw [hi j,hw]
    exact (SlotNFA.accepts_iff_realizes t p w).mpr hW.2.2.1
  have hMin (b : Tree G start)
      (runs : ∀ j, Path edge (root j).1 (b.eval j).val.toList (root j).2) :
      tree.weight≤b.weight := by
    rw [hWeight tree,hWeight b,hw]
    exact hW.2.2.2 (b.eval i).val (b.eval i).property ⟨b,rfl⟩
      ((SlotNFA.accepts_iff_realizes t p _).mp (runs i))
  have hTie (b : Tree G start) (hb : b.eval=tree.eval) : tree.nodes≤b.nodes := by
    rw [hn]
    exact Nat.find_min' feasible ⟨b,by rw [hb,hw],rfl⟩
  obtain ⟨a,ha,hPath⟩ := ATree.exists_annotated_height_bound tree root good f hFan hRun hMin hTie
  obtain ⟨ls,hRoute,hHeight⟩ := a.exists_route_height
  have hB := hPath ls hRoute
  rw [hHeight,ha,SlotNFA.card_state] at hB
  exact ⟨tree,hw,hB⟩

end P13.Completion
