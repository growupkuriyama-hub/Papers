import P13.PhysicalCounting.OracleWalkRefinement

/-! Time for the complete physical countdown walk. A successful
symbolic witness has exactly one fuel test and final comparison
after its last move. Every earlier move uses three local commands,
each with the independently checked bank-wide debit. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def oracleWalkCycleDebit {C : ℕ} (L : OracleWalkLayout C) (n m b w width : ℕ) : ℕ :=
  (4*(C*width)+3)+(10*(C*width)+12)+(walkTickDebit L n m b w width+1)

def oracleWalkDebit {C : ℕ} (L : OracleWalkLayout C) (n m b w width moves : ℕ) : ℕ :=
  moves*oracleWalkCycleDebit L n m b w width+2*(4*(C*width)+3)

theorem oracle_walk_charged {C n m w b width : ℕ} (L : OracleWalkLayout C) (d : Fin n→Fin m→Fin n)
    {g p : WalkV n m b} {k : ℕ}
    (h : ExactMoves (adjacencyStep (ordinalEdge d)) g k p) :
    Charged (oracleWalkCode d) (walkSiteDebit (w:=w) L width) (.count g p k)
      (oracleWalkDebit L n m b w width k) := by
  induction h with
  | stop =>
    have hFinish : Charged (oracleWalkCode d) (walkSiteDebit (w:=w) L width)
        (.finish g g) (4*(C*width)+3) :=
      Charged.halt (a:=g) (by simp [oracleWalkCode,exactWalkController])
    have hCount := Charged.step (a:=g) (rfl : oracleWalkCode d (.count g g 0) g=some (.inl (.finish g g))) hFinish
    simpa only [walkSiteDebit,oracleWalkDebit,Nat.zero_mul,Nat.zero_add,Nat.two_mul] using hCount
  | @step k p a h ih =>
    have hMove := Charged.step (a:=g)
      (rfl : oracleWalkCode d (.move g p a (k+1)) g=some (.inl (.count g (adjacencyStep (ordinalEdge d) p a) k))) ih
    have hChoose := Charged.step (a:=a)
      (rfl : oracleWalkCode d (.choose g p (k+1)) a=some (.inl (.move g p a (k+1)))) hMove
    have hCount := Charged.step (a:=g)
      (rfl : oracleWalkCode d (.count g p (k+1)) g=some (.inl (.choose g p (k+1)))) hChoose
    have hCost : walkSiteDebit (w:=w) L width (.count g p (k+1)) +
        (walkSiteDebit (w:=w) L width (.choose g p (k+1)) +
        (walkSiteDebit (w:=w) L width (.move g p a (k+1)) + oracleWalkDebit L n m b w width k)) =
        oracleWalkDebit L n m b w width (k+1) := by
      simp only [walkSiteDebit,oracleWalkDebit,oracleWalkCycleDebit,Nat.succ_mul]
      omega
    rwa [hCost] at hCount

theorem compiled_oracle_countdown_walk_charged {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let D := oracleWalkDriver L
    let x := raw geom.stateFits d
    let M := compile (CommandLoop.program D)
    let u := encode (mapConfig (pc (0 : Fin 4)) (oracleWalkAt L 0 origin t))
    (∃ as,as.length≤4*oracleWalkDebit L n m b w width fuel ∧
      Within M x (2*(origin+1+C*width)+1) u as ∧ read (unboundedStep M x) u as=none) ↔
      Walk (adjacencyStep (ordinalEdge d)) g fuel p := by
  constructor
  · rintro ⟨as,_,hB,hR⟩
    exact (compiled_oracle_countdown_walk L origin geom d g p fuel t ws bank hl hRows hr).mp ⟨as,hB,hR⟩
  · intro h
    have hs : ∀ q : WalkV n m b, adjacencyStep (ordinalEdge d) q q=q := by
      intro q
      simp [adjacencyStep]
    have he := walk_to_exact_moves _ hs h
    have hState : oracleWalkState (w:=w) (width:=width) L origin (.count g p fuel) 0 (oracleWalkAt L 0 origin t) :=
      ⟨t,ws,rfl,rfl,bank,hl,hRows,hr⟩
    exact (oracleWalkRefinement L origin geom d).compiled_charged hState (oracle_walk_charged L d he)

end P13.Diagnostics.Indexed.PhysicalAdapter
