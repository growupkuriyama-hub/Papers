import P13.PhysicalCounting.OracleWalkRefinement

/-! Actual successful transfers keep caller-owned columns. Rows in
two local reports for the same returned configuration agree, so
the arithmetic and nondeterministic pieces can share one frame. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)
open TwoTrack.CommandLoop

def oracleWalkFramedStateOn {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (old : List (Row C)) (s : WalkSite (WalkV n m b)) (p : Fin 4)
    (cfg : Config L.control N) : Prop :=
  ∃ (t : ℕ→Symbol) (ws : List (Row C)),
    p=s.site ∧ cfg=oracleWalkAt L p origin t ∧
    WalkBank L n m b w width s ws ∧ t origin=marker ∧
    Rows t (origin+1) ws ∧ t (origin+1+C*width)=marker ∧ WalkKeeps L old ws

abbrev oracleWalkFramedState {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (old : List (Row C)) (s : WalkSite (WalkV n m b)) (p : Fin 4)
    (cfg : Config L.control (n*(m*w))) : Prop :=
  oracleWalkFramedStateOn (w:=w) (width:=width) L origin old s p cfg

theorem walk_state_with_frame_on {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (old : List (Row C)) (s : WalkSite (WalkV n m b))
    (q : Fin 4) (v : Config L.control N)
    (h : oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin s q v)
    (hFrame : ∃ t ws, bankTape v=some t ∧ Rows t (origin+1) ws ∧
      ws.length=width ∧ WalkKeeps L old ws) :
    oracleWalkFramedStateOn (N:=N) (w:=w) (width:=width) L origin old s q v := by
  obtain ⟨u,zs,hSite,rfl,hBank,hL,hRows,hR⟩ := h
  obtain ⟨t,ws,hTape,hData,hLength,hKeep⟩ := hFrame
  change some u=some t at hTape
  have ht := Option.some.inj hTape
  subst t
  have hEq : zs=ws := same_rows hRows hData (hBank.length.trans hLength.symm)
  exact ⟨u,zs,hSite,rfl,hBank,hL,hRows,hR,hEq.symm ▸ hKeep⟩

theorem walk_state_with_frame {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (old : List (Row C)) (s : WalkSite (WalkV n m b))
    (q : Fin 4) (v : Config L.control (n*(m*w)))
    (h : oracleWalkState (w:=w) (width:=width) L origin s q v)
    (hFrame : ∃ t ws, bankTape v=some t ∧ Rows t (origin+1) ws ∧
      ws.length=width ∧ WalkKeeps L old ws) :
    oracleWalkFramedState (w:=w) (width:=width) L origin old s q v :=
  walk_state_with_frame_on L origin old s q v h hFrame

private theorem framedStep {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (d : Fin n→Fin m→Fin n) (s : WalkSite (WalkV n m b)) (a : WalkV n m b)
    (old : List (Row C)) (q : Fin 4) (v : Config L.control N)
    (h : walkStepRelOn (w:=w) (width:=width) L origin (oracleWalkCode d s a) (.regular q v))
    (hFrame : ∃ t ws, bankTape v=some t ∧ Rows t (origin+1) ws ∧ ws.length=width ∧ WalkKeeps L old ws) :
    ∃ y, oracleWalkCode d s a=some (.inl y) ∧
      oracleWalkFramedStateOn (N:=N) (w:=w) (width:=width) L origin old y q v := by
  cases hx : oracleWalkCode d s a with
  | none => rw [hx] at h; cases h
  | some out =>
    cases out with
    | inr z => cases z; rw [hx] at h; cases h
    | inl y => rw [hx] at h; exact ⟨y,rfl,walk_state_with_frame_on L origin old y q v h hFrame⟩

theorem walk_call_preserves_columns_on {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (old : List (Row C)) (s : WalkSite (WalkV n m b)) (p q : Fin 4)
    (cfg v : Config L.control N) (cost : ℕ)
    (hS : oracleWalkFramedStateOn (N:=N) (w:=w) (width:=width) L origin old s p cfg)
    (hCall : Call (oracleWalkDriver L) x (origin+1+C*width) p cfg (.regular q v) cost) :
    ∃ (a : WalkV n m b) (y : WalkSite (WalkV n m b)),
      oracleWalkCode d s a=some (.inl y) ∧
      oracleWalkFramedStateOn (N:=N) (w:=w) (width:=width) L origin old y q v := by
  obtain ⟨t,ws,rfl,rfl,bank,hl,hRows,hr,hKeep⟩ := hS
  by_cases hChosen : s.site=1
  · cases s with
    | choose g p f =>
      rcases walk_choose_call_sound_framed_on L origin geom d x g p f t ws bank hl hRows hr
        (.regular q v) cost hCall with hBad | ⟨a,hStep,t',zs,hTape,hData,hLen,hStable⟩
      · cases hBad
      · obtain ⟨y,hy,hNext⟩ := framedStep L origin d (.choose g p f) a old q v hStep
          ⟨t',zs,hTape,hData,hLen,hKeep.trans hStable⟩
        exact ⟨a,y,hy,hNext⟩
    | count | move | finish => simp [WalkSite.site] at hChosen
  · obtain ⟨rep⟩ := walk_report_not_choose_on L origin geom d x hx s t ws bank hl hRows hr hChosen
    have hR := deterministic_report_call L _ _ _ _ _ _ _ _ _ rep.report rep.blind hCall
    let a := P11.FixedTyping.LabelledGraph.Stream.Config.firstIndex n m b
    have hStep := rep.agrees a
    rw [←hR] at hStep
    have hTape := reported_tape L s.site rep.flag rep.head rep.tape q v hR.symm
    obtain ⟨y,hy,hNext⟩ := framedStep L origin d s a old q v hStep
      ⟨rep.tape,rep.rows,hTape,rep.payload,rep.rowLength,hKeep.trans rep.keeps⟩
    exact ⟨a,y,hy,hNext⟩

theorem walk_call_preserves_columns {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (old : List (Row C)) (s : WalkSite (WalkV n m b)) (p q : Fin 4)
    (cfg v : Config L.control (n*(m*w))) (cost : ℕ)
    (hS : oracleWalkFramedState (w:=w) (width:=width) L origin old s p cfg)
    (hCall : Call (oracleWalkDriver L) (raw geom.stateFits d) (origin+1+C*width) p cfg (.regular q v) cost) :
    ∃ (a : WalkV n m b) (y : WalkSite (WalkV n m b)),
      oracleWalkCode d s a=some (.inl y) ∧
      oracleWalkFramedState (w:=w) (width:=width) L origin old y q v :=
  walk_call_preserves_columns_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    old s p q cfg v cost hS hCall

end P13.Diagnostics.Indexed.PhysicalAdapter
