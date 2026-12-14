import P13.PhysicalGuardTree
import P13.PhysicalGuardPorts

/-! Four-way physical routing for a pair of decoded running vertices.
The control uses only bank comparisons; leaf jobs are caller-supplied
routines, so routing does not presume that the alphabet scan succeeded. -/
namespace P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

inductive RunningRoute
  | reject | accept | single | scan
  deriving DecidableEq

def runningGuards {C : ℕ} (reg : GuardPort→Fin C) : GuardTree C RunningRoute :=
  .node (guardRegisters reg ticketGuard)
    (.node (guardRegisters reg readGuard) (.leaf .scan)
      (.node (guardRegisters reg firstGuard) (.leaf .single)
        (.node (guardRegisters reg secondGuard) (.leaf .accept) (.leaf .reject))))
    (.leaf .reject)

def routeJob {n m b : ℕ} (u v : RunningFields n m b) : RunningRoute→EdgeJob (Fin n) (Fin m)
  | .reject => .fixed false
  | .accept => .fixed true
  | .single => .letter u.2.1.pair v.2.2.1 u.2.1.b
  | .scan => .scan u.2.2.1 v.2.2.1

theorem running_guards_exact {C n m b : ℕ} (reg : GuardPort→Fin C) (ws : List (Row C))
    (u v : RunningFields n m b) (hRep : ∀ p, value (column (reg p) ws)=portValue u v p) :
    routeJob u v ((runningGuards reg).select ws)=edgeJob (some (some u)) (some (some v)) := by
  simp only [runningGuards,GuardTree.select,test_fields_on_bank ws _ reg _ hRep,guarded_edge_job_exact]
  rw [←guarded_edge_job_exact]
  by_cases hTicket : testFields (portValue u v) ticketGuard=true
  · simp only [hTicket,if_true,guardedEdgeJob,Bool.not_true,Bool.false_eq_true,if_false]
    split
    · rfl
    · split
      · rfl
      · cases testFields (portValue u v) secondGuard <;> rfl
  · have hNo : testFields (portValue u v) ticketGuard=false := by
      cases h : testFields (portValue u v) ticketGuard <;> simp_all
    simp only [hNo,guardedEdgeJob,Bool.not_false,if_true,Bool.false_eq_true,if_false,routeJob]

theorem running_guard_dispatch {C l n m b : ℕ} (reg : GuardPort→Fin C) (zero : Fin C)
    (u v : RunningFields n m b) (jobs : RunningRoute→AlignedRoutine) (cost : RunningRoute→ℕ)
    (d : Fin n→Fin m→Fin n) (x : Fin l→Bool) (i : Fin (l+2)) (origin : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (post : Bool→(ℕ→Symbol)→Prop)
    (hRep : ∀ p, value (column (reg p) ws)=portValue u v p)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker)
    (hJob : ∀ a h, h origin=marker → Rows h (origin+1) ws → h (origin+1+C*ws.length)=marker →
      ∃ z, AlignedRun (jobs a) x i (origin+1) (origin+1+C*ws.length) (cost a) h z ∧
        post (evaluateEdgeJob d (routeJob u v a)) z) :
    ∃ z, AlignedRun ((runningGuards reg).calls zero jobs) x i (origin+1) (origin+1+C*ws.length)
      ((runningGuards reg).debit ws cost) t z ∧ post (enabledIndexed d (some (some u)) (some (some v))) z := by
  obtain ⟨z,hRun,hPost⟩ := (runningGuards reg).correct zero jobs cost x i origin t ws
    (fun a => post (evaluateEdgeJob d (routeJob u v a))) hl hw hr hJob
  change post (evaluateEdgeJob d (routeJob u v ((runningGuards reg).select ws))) z at hPost
  rw [running_guards_exact reg ws u v hRep,edge_job_exact] at hPost
  exact ⟨z,hRun,hPost⟩

end P13.Diagnostics.Indexed.TransitionTape
