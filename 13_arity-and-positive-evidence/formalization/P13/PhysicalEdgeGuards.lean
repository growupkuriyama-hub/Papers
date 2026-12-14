import P13.DiagnosticGuardFields

/-! Structural job selection is expressed using only fixed lists
of numeric comparisons. The exact raw-table job is a separate
obligation: a true structural guard alone never asserts a letter
edge or a scanned edge. -/
namespace P13.Diagnostics.Indexed.TransitionTape
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape.TwoTrack P11.Complexity.WorkTape.TwoTrack.Wide
open P11.Complexity.WorkTape.TwoTrack.Counter (marker value)

def guardedEdgeJob {n m b : ℕ} :
    Vertex (Fin n) (Fin m) b→Vertex (Fin n) (Fin m) b→EdgeJob (Fin n) (Fin m)
  | some none,some (some v) =>
    if testFields (portValue v v) beginGuard then .letter v.2.1.pair v.2.2.1 v.2.1.a
    else .fixed false
  | some (some u),none =>
    .fixed (testFields (portValue u u) acceptGuard)
  | some (some u),some (some v) =>
    let vals := portValue u v
    if !testFields vals ticketGuard then .fixed false
    else if testFields vals readGuard then .scan u.2.2.1 v.2.2.1
    else if testFields vals firstGuard then .letter u.2.1.pair v.2.2.1 u.2.1.b
    else .fixed (testFields vals secondGuard)
  | _,_ => .fixed false

theorem guarded_edge_job_exact {n m b : ℕ} (u v : Vertex (Fin n) (Fin m) b) :
    guardedEdgeJob u v=edgeJob u v := by
  rcases u with _|(_|⟨i,t,x,f⟩) <;> rcases v with _|(_|⟨j,s,y,g⟩) <;>
    simp only [guardedEdgeJob,edgeJob,begin_guard_exact,accept_guard_exact,ticket_guard_exact,
      read_guard_exact,first_guard_exact,second_guard_exact,Bool.not_eq_true]
  · congr 1
    apply Bool.eq_iff_iff.mpr
    exact (accept_guard_exact _ _).trans (Iff.of_eq decide_eq_true_eq).symm
  · have hg : testFields (portValue (i,t,x,f) (j,s,y,g)) ticketGuard=false ↔ s≠t := by
      rw [← Bool.not_eq_true]
      exact not_congr (ticket_guard_exact (i,t,x,f) (j,s,y,g))
    have hSecond : testFields (portValue (i,t,x,f) (j,s,y,g)) secondGuard=
        (decide (i=1 ∧ j=2 ∧ x=t.pair ∧ y=t.pair ∧ g=full b) : Bool) :=
      Bool.eq_iff_iff.mpr ((second_guard_exact (i,t,x,f) (j,s,y,g)).trans
        (Iff.of_eq decide_eq_true_eq).symm)
    simp only [Bool.not_eq_true',hg,hSecond]

theorem guarded_ordinal_edge_exact {n m b : ℕ} (d : Fin n→Fin m→Fin n)
    (i j : Fin (vertexWidth n m b)) :
    evaluateEdgeJob d (guardedEdgeJob (vertexCodec n m b i) (vertexCodec n m b j))=ordinalEdge d i j := by
  rw [guarded_edge_job_exact]
  exact ordinal_edge_job_exact d i j

/-- Execute a given structural guard on its decoded fields. The
tape is nondestructive, even when the guard short circuits. -/
theorem physical_field_guard_first {C l n m k : ℕ} (register : GuardPort→Fin C) (zero : Fin C)
    (u v : RunningFields n m k) (tests : List FieldTest) (x : Fin l→Bool) (i : Fin (l+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hData : ∀ p, value (column (register p) ws)=portValue u v p)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let plan := guardRegisters register tests
    let D := guardDriver zero plan
    let start := driveStart D 0 i (b+1) t
    let stop := guardReturn plan (testFields (portValue u v) tests)
    ∃ (as : List (Fin 1)) (z : ℕ→P11.Complexity.WorkTape.TwoTrack.Symbol),
      as.length≤tests.length*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) x (b+1+C*ws.length) start as ∧
      FirstExit (drive D) x (nodeExit (guardDone plan)) start as (driveStart D stop i (b+1) z) ∧
      (decide (stop.val=plan.length) : Bool)=testFields (portValue u v) tests ∧
      Rows z (b+1) ws ∧ (∀ p,p≤b ∨ b+C*ws.length<p → z p=t p) := by
  obtain ⟨as,z,hT,hS,hE,hR,hP⟩ := guard_first zero (guardRegisters register tests) x i b t ws hl hw hr
  simp only [test_fields_on_bank ws tests register (portValue u v) hData] at hE
  have hTime : as.length≤tests.length*(4*(C*ws.length)+3) := by
    simpa only [guardRegisters,List.length_map] using hT
  exact ⟨as,z,hTime,hS,hE,guard_ok_exact _ _,hR,hP⟩

end P13.Diagnostics.Indexed.TransitionTape
