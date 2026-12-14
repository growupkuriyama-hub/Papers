import P13.PhysicalCounting.OracleWalkChoose

/-! Exact physical implementation of the four-site countdown walk.
The refinement relates only the live bank and command entry to the
indexed state. It is sound for arbitrary low-level choices. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P11.Complexity.IndexedMachine
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

theorem walk_report_not_choose_on {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (s : WalkSite (WalkV n m b)) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width s ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (hn : s.site≠1) :
    Nonempty (WalkDetReportOn (w:=w) (width:=width) L origin x d s t ws) := by
  cases s with
  | count g p k =>
    exact walk_count_report_on L origin x d g p k t ws bank hl hRows hr
  | choose g p k => exact (hn rfl).elim
  | move g p a k =>
    cases k with
    | zero => exact (Nat.not_lt_zero _ bank.extra.1).elim
    | succ k => exact walk_tick_report_on L origin geom d x hx g p a k t ws bank hl hRows hr
  | finish g p =>
    exact walk_finish_report_on L origin x d g p t ws bank hl hRows hr

theorem walk_report_not_choose {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (s : WalkSite (WalkV n m b)) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width s ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (hn : s.site≠1) :
    Nonempty (WalkDetReport (width:=width) L origin geom.stateFits d s t ws) :=
  walk_report_not_choose_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    s t ws bank hl hRows hr hn

private theorem walkRel_accept {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (N : ℕ) (next : Option (WalkSite (WalkV n m b)⊕Unit))
    (h : walkStepRelOn (N:=N) (w:=w) (width:=width) L origin next .accept) :
    next=some (.inr ()) := by
  rcases next with _|(_|⟨⟩) <;> first | rfl | exact (False.elim h)

private theorem walkRel_regular {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (next : Option (WalkSite (WalkV n m b)⊕Unit)) (q : Fin 4) (v : Config L.control N)
    (h : walkStepRelOn (w:=w) (width:=width) L origin next (.regular q v)) :
    ∃ y, next=some (.inl y) ∧ oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin y q v := by
  rcases next with _|(s|_) <;> first | exact ⟨s,rfl,h⟩ | exact (False.elim h)

private theorem walkRel_halt {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (r : Result 4 L.control N)
    (h : walkStepRelOn (n:=n) (m:=m) (w:=w) (width:=width) (b:=b) L origin (some (.inr ())) r) :
    r=.accept := by
  cases r <;> first | rfl | exact (False.elim h)

private theorem walkRel_step {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (y : WalkSite (WalkV n m b)) (r : Result 4 L.control N)
    (h : walkStepRelOn (w:=w) (width:=width) L origin (some (.inl y)) r) :
    ∃ q v, r=.regular q v ∧ oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin y q v := by
  cases r with
  | accept => exact (False.elim h)
  | reject => exact (False.elim h)
  | regular q v => exact ⟨q,v,rfl,h⟩

def oracleWalkRefinementOn {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d) :
    Refines (oracleWalkDriver L) x (origin+1+C*width) (oracleWalkCode (b:=b) d)
      (walkSiteDebit (w:=w) L width) where
  state := oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin
  noDirect := by
    intro s p cfg w hs hbad
    obtain ⟨t,ws,rfl,rfl,bank,hl,hRows,hr⟩ := hs
    by_cases hChosen : s.site=1
    · have hb := walk_before_unpack L x s.site origin t w hbad
      rw [hChosen] at hb
      exact (Guess.select_never_accepts L.vertexCount L.guess L.rangeScratch x
        (blockAt (L.block 1).source origin t) (by intro h; cases h) w) hb.replay
    · obtain ⟨rep⟩ := walk_report_not_choose_on L origin geom d x hx s t ws bank hl hRows hr hChosen
      exact deterministic_report_no_direct L _ _ _ _ _ _ _ _ _ rep.report rep.blind w hbad
  soundHalt := by
    intro s p cfg cost hs hCall
    obtain ⟨t,ws,rfl,rfl,bank,hl,hRows,hr⟩ := hs
    by_cases hChosen : s.site=1
    · cases s with
      | choose g q f =>
        rcases walk_choose_call_sound_on L origin geom d x g q f t ws bank hl hRows hr .accept cost hCall with he|⟨a,he⟩
        · cases he
        · exact ⟨a,walkRel_accept L origin N _ he⟩
      | count | move | finish => simp [WalkSite.site] at hChosen
    · obtain ⟨rep⟩ := walk_report_not_choose_on L origin geom d x hx s t ws bank hl hRows hr hChosen
      have hR := deterministic_report_call L _ _ _ _ _ _ _ _ _ rep.report rep.blind hCall
      have hA := rep.agrees (firstIndex n m b)
      rw [←hR] at hA
      exact ⟨_,walkRel_accept L origin N _ hA⟩
  soundStep := by
    intro s p cfg q v cost hs hCall
    obtain ⟨t,ws,rfl,rfl,bank,hl,hRows,hr⟩ := hs
    by_cases hChosen : s.site=1
    · cases s with
      | choose g p f =>
        rcases walk_choose_call_sound_on L origin geom d x g p f t ws bank hl hRows hr (.regular q v) cost hCall with he|⟨a,he⟩
        · cases he
        · obtain ⟨y,hy,hState⟩ := walkRel_regular L origin _ q v he
          exact ⟨a,y,hy,hState⟩
      | count | move | finish => simp [WalkSite.site] at hChosen
    · obtain ⟨rep⟩ := walk_report_not_choose_on L origin geom d x hx s t ws bank hl hRows hr hChosen
      have hR := deterministic_report_call L _ _ _ _ _ _ _ _ _ rep.report rep.blind hCall
      have hA := rep.agrees (firstIndex n m b)
      rw [←hR] at hA
      obtain ⟨y,hy,hState⟩ := walkRel_regular L origin _ q v hA
      exact ⟨_,y,hy,hState⟩
  completeHalt := by
    intro s p cfg a hs hStep
    obtain ⟨t,ws,rfl,rfl,bank,hl,hRows,hr⟩ := hs
    have hn : s.site≠1 := by
      intro he
      cases s with
      | choose => cases hStep
      | count | move | finish => simp [WalkSite.site] at he
    obtain ⟨rep⟩ := walk_report_not_choose_on L origin geom d x hx s t ws bank hl hRows hr hn
    obtain ⟨cost,hT,hCall⟩ := report_makes_call L _ _ _ _ _ _ _ _ _ rep.report
    have hA := rep.agrees a
    rw [hStep] at hA
    have hR := walkRel_halt (b:=b) (width:=width) L origin _ hA
    rw [hR] at hCall
    exact ⟨cost,hCall,hT⟩
  completeStep := by
    intro s p cfg a y hs hStep
    obtain ⟨t,ws,rfl,rfl,bank,hl,hRows,hr⟩ := hs
    by_cases hChosen : s.site=1
    · cases s with
      | choose g p f =>
        change some (Sum.inl (β:=Unit) (WalkSite.move g p a f))=some (Sum.inl y) at hStep
        injection hStep with he
        cases he
        obtain ⟨u,cost,hCall,hCost,hState⟩ :=
          walk_choose_call_complete_on L origin geom x g p a f t ws bank hl hRows hr
        exact ⟨_,_,cost,hCall,hCost,hState⟩
      | count | move | finish => simp [WalkSite.site] at hChosen
    · obtain ⟨rep⟩ := walk_report_not_choose_on L origin geom d x hx s t ws bank hl hRows hr hChosen
      obtain ⟨cost,hT,hCall⟩ := report_makes_call L _ _ _ _ _ _ _ _ _ rep.report
      have hA := rep.agrees a
      rw [hStep] at hA
      obtain ⟨q,v,hR,hState⟩ := walkRel_step (width:=width) L origin y _ hA
      rw [hR] at hCall
      exact ⟨q,v,cost,hCall,hT,hState⟩

def oracleWalkRefinement {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) :
    Refines (oracleWalkDriver L) (raw geom.stateFits d) (origin+1+C*width) (oracleWalkCode (b:=b) d)
      (walkSiteDebit (w:=w) L width) :=
  oracleWalkRefinementOn L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)

theorem compiled_oracle_countdown_walk_on {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let D := oracleWalkDriver L
    let M := compile (CommandLoop.program D)
    let u := encode (mapConfig (pc (0 : Fin 4)) (oracleWalkAt (n:=N) L 0 origin t))
    (∃ w, Within M x (2*(origin+1+C*width)+1) u w ∧ read (unboundedStep M x) u w=none) ↔
      Walk (adjacencyStep (ordinalEdge d)) g fuel p := by
  have hState : oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin (.count g p fuel) 0 (oracleWalkAt L 0 origin t) :=
    ⟨t,ws,rfl,rfl,bank,hl,hRows,hr⟩
  exact ((oracleWalkRefinementOn L origin geom d x hx).compiled_iff hState).trans
    (oracle_countdown_walk_exact (ordinalEdge d) g p fuel)

theorem compiled_oracle_countdown_walk {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let D := oracleWalkDriver L
    let x := raw geom.stateFits d
    let M := compile (CommandLoop.program D)
    let u := encode (mapConfig (pc (0 : Fin 4)) (oracleWalkAt L 0 origin t))
    (∃ w, Within M x (2*(origin+1+C*width)+1) u w ∧ read (unboundedStep M x) u w=none) ↔
      Walk (adjacencyStep (ordinalEdge d)) g fuel p :=
  compiled_oracle_countdown_walk_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g p fuel t ws bank hl hRows hr

end P13.Diagnostics.Indexed.PhysicalAdapter
