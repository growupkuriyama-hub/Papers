import P13.PhysicalCounting.OracleWalkSelection
import P13.PhysicalCounting.OracleWalkFrameTools

/-! The fuel guard, final comparison and legal selected tick each
have one exact physical report. The report carries the successor
bank and its static constants. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P11.Complexity.IndexedMachine
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

abbrev WalkV (n m b : ℕ) := Fin (vertexWidth n m b)

def oracleWalkCode {n m b : ℕ} (d : Fin n→Fin m→Fin n) : Code (WalkSite (WalkV n m b)) (WalkV n m b) Unit :=
  exactWalkController (adjacencyStep (ordinalEdge d))

def walkStepRelOn {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ) :
    Option (WalkSite (WalkV n m b) ⊕ Unit)→Result 4 L.control N→Prop
  | none,.reject => True
  | some (.inr ()),.accept => True
  | some (.inl s),.regular q cfg => oracleWalkStateOn (w:=w) (width:=width) L origin s q cfg
  | _,_ => False

abbrev walkStepRel {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ) :
    Option (WalkSite (WalkV n m b) ⊕ Unit)→Result 4 L.control (n*(m*w))→Prop :=
  walkStepRelOn (w:=w) (width:=width) L origin

def walkTickDebit {C : ℕ} (L : OracleWalkLayout C) (n m b w width : ℕ) : ℕ :=
  seedPairCost L.edge.left L.edge.right L.seedOld L.seedNew width+1+
  (rawEdgeGlobalDebit C width n m w b+1+(2*(4*(C*width)+3)+1))+1+(4*(C*width)+3)

def walkSiteDebit {C n m w b : ℕ} (L : OracleWalkLayout C) (width : ℕ)
    (s : WalkSite (WalkV n m b)) : ℕ :=
  match s with
  | .count .. | .finish .. => 4*(C*width)+3
  | .choose .. => 10*(C*width)+12
  | .move .. => walkTickDebit L n m b w width+1

structure WalkDetReportOn {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (x : Fin N→Bool) (d : Fin n→Fin m→Fin n) (s : WalkSite (WalkV n m b)) (t : ℕ→Symbol) (ws : List (Row C)) where
  flag : Fin 2
  head : ℕ
  tape : ℕ→Symbol
  rows : List (Row C)
  payload : Rows tape (origin+1) rows
  rowLength : rows.length=width
  keeps : WalkKeeps L ws rows
  report : Block.Report (L.block s.site) x (origin+1+C*width) origin t flag head tape
    (walkSiteDebit (w:=w) L width s)
  blind : ∀ cfg a a', TwoTrack.step (L.block s.site).source x cfg a=
    TwoTrack.step (L.block s.site).source x cfg a'
  agrees : ∀ a, walkStepRelOn (w:=w) (width:=width) L origin (oracleWalkCode d s a)
    (walkReportedResult (n:=N) L s.site flag head tape)

abbrev WalkDetReport {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (s : WalkSite (WalkV n m b)) (t : ℕ→Symbol) (ws : List (Row C)) :=
  WalkDetReportOn (w:=w) (width:=width) L origin (raw h d) d s t ws

private theorem constant_get {C n m b w : ℕ} (L : OracleWalkLayout C) (ws : List (Row C))
    (h : L.fixedBank n m b w ws) (k : Fin C) (u : ℕ) (hu : (k,u)∈L.constants n m b w) :
    value (column k ws)=u := h (k,u) hu

theorem walk_count_report_on {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (x : Fin N→Bool) (d : Fin n→Fin m→Fin n) (g p : WalkV n m b) (k : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (bank : WalkBank L n m b w width (.count g p k) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    Nonempty (WalkDetReportOn (w:=w) (width:=width) L origin x d (.count g p k) t ws) := by
  have hz := constant_get L ws bank.fixed L.edge.zero 0 (by simp [OracleWalkLayout.constants])
  have hFuel : value (column L.fuel ws)=k := bank.fuel
  have hw := bank.length
  have hbr := compare_report L.edge.zero L.fuel x origin t ws hl hRows
    (by simpa only [hw] using hr) (by rw [hw])
  rw [hw,hz,hFuel] at hbr
  refine ⟨⟨flagLabel (decide (0≠k)),origin,t,ws,hRows,hw,.refl L ws,hbr,?_ ,?_⟩⟩
  · exact compare_block_blind L.edge.zero L.fuel x
  · intro a
    cases k with
    | zero =>
      change oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin (.finish g p) 3 (oracleWalkAt L 3 origin t)
      exact ⟨t,ws,rfl,rfl,⟨hw,bank.fixed,bank.current,bank.goal,bank.fuel,trivial⟩,hl,hRows,hr⟩
    | succ k =>
      change oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin (.choose g p (k+1)) 1 (oracleWalkAt L 1 origin t)
      exact ⟨t,ws,rfl,rfl,⟨hw,bank.fixed,bank.current,bank.goal,bank.fuel,by exact Nat.zero_lt_succ _⟩,hl,hRows,hr⟩

theorem walk_count_report {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (g p : WalkV n m b) (k : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (bank : WalkBank L n m b w width (.count g p k) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    Nonempty (WalkDetReport (width:=width) L origin h d (.count g p k) t ws) :=
  walk_count_report_on L origin (raw h d) d g p k t ws bank hl hRows hr

theorem walk_finish_report_on {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (x : Fin N→Bool) (d : Fin n→Fin m→Fin n) (g p : WalkV n m b)
    (t : ℕ→Symbol) (ws : List (Row C)) (bank : WalkBank L n m b w width (.finish g p) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    Nonempty (WalkDetReportOn (w:=w) (width:=width) L origin x d (.finish g p) t ws) := by
  have hc : value (column L.current ws)=p.val := bank.current
  have hg : value (column L.goal ws)=g.val := bank.goal
  have hw := bank.length
  have hbr := compare_report L.current L.goal x origin t ws hl hRows
    (by simpa only [hw] using hr) (by rw [hw])
  rw [hw,hc,hg] at hbr
  refine ⟨⟨flagLabel (decide (p.val≠g.val)),origin,t,ws,hRows,hw,.refl L ws,hbr,?_ ,?_⟩⟩
  · exact compare_block_blind L.current L.goal x
  · intro a
    by_cases he : p=g
    · subst p
      simp [oracleWalkCode,exactWalkController,WalkSite.site,walkReportedResult,flagLabel,walkStepRelOn]
    · have hv : p.val≠g.val := fun h => he (Fin.ext h)
      simp [oracleWalkCode,exactWalkController,WalkSite.site,walkReportedResult,flagLabel,walkStepRelOn,he,hv]

theorem walk_finish_report {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (g p : WalkV n m b)
    (t : ℕ→Symbol) (ws : List (Row C)) (bank : WalkBank L n m b w width (.finish g p) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    Nonempty (WalkDetReport (width:=width) L origin h d (.finish g p) t ws) :=
  walk_finish_report_on L origin (raw h d) d g p t ws bank hl hRows hr


theorem walk_tick_report_on {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width)
    (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g p a : WalkV n m b) (k : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (bank : WalkBank L n m b w width (.move g p a (k+1)) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    Nonempty (WalkDetReportOn (w:=w) (width:=width) L origin x d (.move g p a (k+1)) t ws) := by
  have hW := bank.length
  have hCur : value (column L.current ws)=p.val := bank.current
  have hGuess : value (column L.guess ws)=a.val := bank.extra.2
  have hFuel : value (column L.fuel ws)=k+1 := bank.fuel
  have hOnePair : (L.edge.one,1)∈L.constants n m b w := by simp [OracleWalkLayout.constants]
  have hOneSafe := geom.constantsSafe _ hOnePair
  have hOneCur : L.edge.one≠L.current := by
    intro hh; exact hOneSafe.2 (by simp [OracleWalkLayout.mutables,hh])
  have hCurFuel : L.current≠L.fuel := by
    have hNo : L.current∉[L.guess,L.rangeScratch,L.fuel] := (List.nodup_cons.mp geom.distinct).1
    intro he; exact hNo (by simp [he])
  have hGoalCur : L.goal≠L.current := by
    intro he
    exact geom.goalStable (by simp [OracleWalkLayout.mutables,he])
  have hGoalFuel : L.goal≠L.fuel := by
    intro he
    exact geom.goalStable (by simp [OracleWalkLayout.mutables,he])
  obtain ⟨u,out,hRun,hOut,hLen,hVal,hDec,hKeep,hL,hR⟩ :=
    physical_prefix_countdown_tick L.edge L.current L.guess L.fuel p a geom.stateFits d x hx
      geom.protect geom.entryProtect geom.disjoint geom.prevL geom.prevR geom.fixedEdge
      origin t ws L.seedOld L.seedNew
      (seed_ready_old geom ws bank.fixed p hCur) (seed_ready_new geom ws bank.fixed a hGuess)
      geom.seedProtect geom.currentSafe geom.guessSafe hOneSafe.1 geom.fuelSafe hCurFuel.symm hOneCur
      hCurFuel (by omega) hCur hGuess
      (bank.fixed (L.edge.zero,0) (by simp [OracleWalkLayout.constants]))
      (bank.fixed _ hOnePair)
      (bank.fixed (L.edge.two,2) (by simp [OracleWalkLayout.constants]))
      (bank.fixed (L.edge.full,b) (by simp [OracleWalkLayout.constants]))
      (bank.fixed (L.edge.width,w) (by simp [OracleWalkLayout.constants]))
      (bank.fixed (L.edge.alphabet,m) (by simp [OracleWalkLayout.constants]))
      (bank.fixed (L.edge.stride,m*w) (by simp [OracleWalkLayout.constants]))
      geom.widthPos (by rw [hW]; exact geom.widthFits) (by rw [hW]; exact geom.tableFits)
      hl hRows (by rwa [hW])
  rw [hW] at hRun hLen hR
  have hFrame : WalkKeeps L ws out := by
    intro j hSafe hStable
    exact hKeep j hSafe
      (fun he => hStable (by simp [OracleWalkLayout.mutables,he]))
      (fun he => hStable (by simp [OracleWalkLayout.mutables,he]))
  refine ⟨⟨0,origin+1,u,out,hOut,hLen,hFrame,tick_report L x origin t u _ hRun,tick_block_blind L _,?_⟩⟩
  intro _
  change oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin (.count g (adjacencyStep (ordinalEdge d) p a) k) 0 (oracleWalkAt L 0 origin u)
  refine ⟨u,out,rfl,rfl,⟨hLen,?_,hVal,?_,?_,trivial⟩,hL,hOut,hR⟩
  · apply L.fixed_transport n m b w ws out bank.fixed
    intro kv hk
    have hc := geom.constantsSafe kv hk
    exact hKeep kv.1 hc.1 (fun he => hc.2 (by simp [OracleWalkLayout.mutables,he]))
      (fun he => hc.2 (by simp [OracleWalkLayout.mutables,he]))
  · exact (congrArg value (hKeep L.goal geom.goalSafe hGoalCur hGoalFuel)).trans bank.goal
  · change value (column L.fuel out)=k
    omega

theorem walk_tick_report {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width)
    (d : Fin n→Fin m→Fin n) (g p a : WalkV n m b) (k : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (bank : WalkBank L n m b w width (.move g p a (k+1)) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    Nonempty (WalkDetReport (width:=width) L origin geom.stateFits d (.move g p a (k+1)) t ws) :=
  walk_tick_report_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g p a k t ws bank hl hRows hr

end P13.Diagnostics.Indexed.PhysicalAdapter
