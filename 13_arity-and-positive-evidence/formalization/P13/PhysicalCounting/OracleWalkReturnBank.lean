import P13.PhysicalCounting.OracleWalkReturn
import P13.PhysicalCounting.OracleWalkFrame

/-! The return point of a successful prepared walk is its final comparison,
with both heads restored to the callable positions and live bank restored. -/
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

private theorem before_then {q n c : ℕ} {M : Source q c} {x : Fin n→Bool}
    {exit : Fin q→Bool} {s t : Config q n} {ws : List (Fin c)} (a : Fin c)
    (h : BeforeExit M x exit s ws t) (he : atExit exit t=false) :
    BeforeExit M x exit s (ws++[a]) (TwoTrack.step M x t a) := by
  induction h with
  | nil => exact .cons he (.nil _)
  | cons h _ ih => exact .cons h (ih he)

private theorem bounded_prefix {q n c k : ℕ} {M : Source q c} {x : Fin n→Bool}
    {s : Config q n} (as bs : List (Fin c)) (h : BoundedTrace M x k s (as++bs)) :
    BoundedTrace M x k s as := by
  induction as generalizing s with
  | nil => exact .nil h.initial_head_le
  | cons a as ih =>
    cases h with
    | cons h₀ h₁ => exact .cons h₀ (ih h₁)

private theorem walk_halt_site {n m b : ℕ}
    (d : Fin n→Fin m→Fin n) (s : WalkSite (WalkV n m b)) (a : WalkV n m b)
    (h : oracleWalkCode d s a=some (.inr ())) :
    s=.finish s.goal s.goal := by
  cases s with
  | count g p k => cases k <;> cases h
  | choose => cases h
  | move g p a k => cases k <;> cases h
  | finish g p =>
    by_cases he : p=g
    · simp [he,WalkSite.goal]
    · simp [oracleWalkCode,exactWalkController,he] at h

private theorem walk_step_goal {n m b : ℕ}
    (d : Fin n→Fin m→Fin n) (s u : WalkSite (WalkV n m b)) (a : WalkV n m b)
    (h : oracleWalkCode d s a=some (.inl u)) : u.goal=s.goal := by
  cases s with
  | count g p k => cases k <;> (cases h; rfl)
  | choose => cases h; rfl
  | move g p a k =>
    cases k with
    | zero => cases h
    | succ k => cases h; rfl
  | finish g p => by_cases he : p=g <;> simp [oracleWalkCode,exactWalkController,he] at h

private theorem finish_preserves_tape {C n : ℕ} (L : OracleWalkLayout C) (origin : ℕ)
    (x : Fin n→Bool) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws)
    (hr : t (origin+1+C*ws.length)=marker)
    (v : Config L.control n) (ys : List (Fin 2))
    (hE : FirstExit ((oracleWalkDriver L).cmd 3) x ((oracleWalkDriver L).exit 3)
      (oracleWalkAt L 3 origin t) ys v) :
    ∃ pcFin : Fin L.control, v=alignedAt pcFin 0 origin t := by
  let B := L.block 3
  let fits := L.block_fits 3
  have hx : (oracleWalkDriver L).exit 3=padExit B.exit := by
    funext q
    exact pad_returned_isSome _ q
  rw [hx] at hE
  change FirstExit (pad fits B.source) x (padExit B.exit)
    (mapConfig (Fin.castLE fits) (blockAt B.source origin t)) ys v at hE
  obtain ⟨u,rfl,hU⟩ := pad_first_inverse fits B.source x B.exit _ _ _ hE
  obtain ⟨pcFin,zs,hModel,_,_,_⟩ := compare_report L.current L.goal x origin t ws hl hRows hr le_rfl
  have hu := hU.same_result (compare_block_blind L.current L.goal x) hModel
  rw [hu]
  exact ⟨pcFin.castLE fits,rfl⟩

theorem oracle_walk_pending_frame_on {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    {last : Config (4*L.control) N} {p : Fin 4} {cfg : Config L.control N}
    (hP : Pending (oracleWalkDriver L) x (origin+1+C*width) last p cfg)
    {s : WalkSite (WalkV n m b)} {old : List (Row C)}
    (hS : oracleWalkFramedStateOn (N:=N) (w:=w) (width:=width) L origin old s p cfg) :
    ∃ (pcFin : Fin (4*L.control)) (t : ℕ→Symbol) (ws : List (Row C)),
      last=alignedAt pcFin 0 origin t ∧ WalkBank L n m b w width (.finish s.goal s.goal) ws ∧
      t origin=marker ∧ Rows t (origin+1) ws ∧ t (origin+1+C*width)=marker ∧ WalkKeeps L old ws := by
  let R := oracleWalkRefinementOn L origin geom d x hx
  induction hP generalizing s with
  | @inside p s t ws a hPre _ hE hStep _ =>
    have hh := before_then a hPre hE
    rw [hStep] at hh
    obtain ⟨t,ws,hSite,hCfg,bank,hl,hRows,hr,_⟩ := hS
    exact (R.noDirect ⟨t,ws,hSite,hCfg,bank,hl,hRows,hr⟩ hh).elim
  | final hE hB hRet hLast =>
    obtain ⟨t,ws,hSite,hCfg,bank,hl,hRows,hr,hKeeps⟩ := hS
    obtain ⟨a,ha⟩ := R.soundHalt ⟨t,ws,hSite,hCfg,bank,hl,hRows,hr⟩ ⟨_,_,_,hE,hB,hRet,rfl⟩
    have hs := walk_halt_site d s a ha
    rw [hs] at hSite bank
    simp only [WalkSite.site] at hSite
    subst_vars
    obtain ⟨pcFin,hPC⟩ := finish_preserves_tape L origin x t ws hl hRows
      (by simpa only [bank.length] using hr) _ _ hE
    exact ⟨pc 3 pcFin,t,ws,by rw [hPC]; rfl,bank,hl,hRows,hr,hKeeps⟩
  | next hE hB hRet _ ih =>
    obtain ⟨a,s',ha,hs'⟩ := walk_call_preserves_columns_on L origin geom d x hx old s _ _ _ _ _
      hS ⟨_,_,_,hE,hB,hRet,rfl⟩
    have hGoal := walk_step_goal d s s' a ha
    simpa only [hGoal] using ih hs'

theorem oracle_walk_pending_frame {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    {last : Config (4*L.control) (n*(m*w))} {p : Fin 4} {cfg : Config L.control (n*(m*w))}
    (hP : Pending (oracleWalkDriver L) (raw geom.stateFits d) (origin+1+C*width) last p cfg)
    {s : WalkSite (WalkV n m b)} {old : List (Row C)}
    (hS : oracleWalkFramedState (w:=w) (width:=width) L origin old s p cfg) :
    ∃ (pcFin : Fin (4*L.control)) (t : ℕ→Symbol) (ws : List (Row C)),
      last=alignedAt pcFin 0 origin t ∧ WalkBank L n m b w width (.finish s.goal s.goal) ws ∧
      t origin=marker ∧ Rows t (origin+1) ws ∧ t (origin+1+C*width)=marker ∧ WalkKeeps L old ws :=
  oracle_walk_pending_frame_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    hP hS

theorem oracle_walk_pending_bank {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    {last : Config (4*L.control) (n*(m*w))} {p : Fin 4} {cfg : Config L.control (n*(m*w))}
    (hP : Pending (oracleWalkDriver L) (raw geom.stateFits d) (origin+1+C*width) last p cfg)
    {s : WalkSite (WalkV n m b)} (hS : oracleWalkState (w:=w) (width:=width) L origin s p cfg) :
    ∃ (pcFin : Fin (4*L.control)) (t : ℕ→Symbol) (ws : List (Row C)),
      last=alignedAt pcFin 0 origin t ∧ WalkBank L n m b w width (.finish s.goal s.goal) ws ∧
      t origin=marker ∧ Rows t (origin+1) ws ∧ t (origin+1+C*width)=marker := by
  obtain ⟨u,zs,hSite,hCfg,hBank,hLeft,hRows,hRight⟩ := hS
  obtain ⟨qr,u,zs,hLast,hBank,hLeft,hRows,hRight,_⟩ :=
    oracle_walk_pending_frame L origin geom d hP
      ⟨u,zs,hSite,hCfg,hBank,hLeft,hRows,hRight,.refl L zs⟩
  exact ⟨qr,u,zs,hLast,hBank,hLeft,hRows,hRight⟩

theorem returning_walk_preserves_columns_on {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (4*L.control+1) N) (as : List (Fin 2))
    (hE : FirstExit (returningOracleWalk L) x AcceptReturn.exit
      (returningOracleWalkAt L origin t) as v)
    (hB : BoundedTrace (returningOracleWalk L) x (origin+1+C*width)
      (returningOracleWalkAt L origin t) as) :
    ∃ (u : ℕ→Symbol) (zs : List (Row C)),
      v=alignedAt AcceptReturn.returnPC 0 origin u ∧
      WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker ∧ WalkKeeps L ws zs := by
  let D := oracleWalkDriver L
  let s₀ := oracleWalkAt (n:=N) L 0 origin t
  let s := mapConfig (pc (0 : Fin 4)) s₀
  obtain ⟨ys,a,last,rfl,hV,hR,hLive,hStep,hBound⟩ :=
    AcceptReturn.to_acceptance (CommandLoop.program D) x s v as
      (by dsimp [s,s₀,oracleWalkAt]; intro h; cases h) hE hB
  have hBefore := bounded_prefix ys [a] hBound
  have hP := pending_of_boundary D x 0 s₀ last ys a hLive hStep hBefore hR
  have hState : oracleWalkFramedStateOn (N:=N) (w:=w) (width:=width) L origin ws (.count g p fuel) 0 s₀ :=
    ⟨t,ws,rfl,rfl,bank,hl,hRows,hr,.refl L ws⟩
  obtain ⟨cp,u,zs,hL,hBank,hMark,hCols,hEnd,hKeep⟩ := oracle_walk_pending_frame_on L origin geom d x hx hP hState
  exact ⟨u,zs,by rw [hV,hL]; rfl,hBank,hMark,hCols,hEnd,hKeep⟩

theorem returning_walk_preserves_columns {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (4*L.control+1) (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (returningOracleWalk L) (raw geom.stateFits d) AcceptReturn.exit
      (returningOracleWalkAt L origin t) as v)
    (hB : BoundedTrace (returningOracleWalk L) (raw geom.stateFits d) (origin+1+C*width)
      (returningOracleWalkAt L origin t) as) :
    ∃ (u : ℕ→Symbol) (zs : List (Row C)),
      v=alignedAt AcceptReturn.returnPC 0 origin u ∧
      WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker ∧ WalkKeeps L ws zs :=
  returning_walk_preserves_columns_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g p fuel t ws bank hl hRows hr v as hE hB


theorem returning_walk_bank {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (4*L.control+1) (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (returningOracleWalk L) (raw geom.stateFits d) AcceptReturn.exit
      (returningOracleWalkAt L origin t) as v)
    (hB : BoundedTrace (returningOracleWalk L) (raw geom.stateFits d) (origin+1+C*width)
      (returningOracleWalkAt L origin t) as) :
    ∃ (u : ℕ→Symbol) (zs : List (Row C)),
      v=alignedAt AcceptReturn.returnPC 0 origin u ∧
      WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker := by
  obtain ⟨u,zs,hV,hBank,hLeft,hData,hRight,_⟩ :=
    returning_walk_preserves_columns L origin geom d g p fuel t ws bank hl hRows hr v as hE hB
  exact ⟨u,zs,hV,hBank,hLeft,hData,hRight⟩

/-- A successful bounded walk has a returning trace in the actual compiled
binary machine. The returned bank witnesses a zero countdown at the goal. -/
theorem compiled_returning_walk_framed_on {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (hWalk : Walk (adjacencyStep (ordinalEdge d)) g fuel p) :
    let M := compile (returningOracleWalk L)
    let s := encode (returningOracleWalkAt (n:=N) L origin t)
    ∃ (as : List (Fin 2)) (u : ℕ→Symbol) (zs : List (Row C)), as.length≤4*oracleWalkDebit L n m b w width fuel ∧
      Within M x (2*(origin+1+C*width)+1) s as ∧
      read (unboundedStep M x) s as=encode (alignedAt AcceptReturn.returnPC 0 origin u) ∧
      WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker ∧ WalkKeeps L ws zs := by
  obtain ⟨v,as,hCost,hE,hB⟩ := returning_walk_complete_on L origin geom d x hx g p fuel t ws bank hl hRows hr hWalk
  obtain ⟨u,zs,hV,hBank,hLeft,hPayload,hRight,hKeep⟩ :=
    returning_walk_preserves_columns_on L origin geom d x hx g p fuel t ws bank hl hRows hr v as hE hB
  refine ⟨expand as,u,zs,by rw [Counter.expand_length]; omega,hB.expand,?_,hBank,hLeft,hPayload,hRight,hKeep⟩
  rw [read_expand,hE.before.replay,hV]

theorem compiled_returning_walk_framed {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (hWalk : Walk (adjacencyStep (ordinalEdge d)) g fuel p) :
    let x := raw geom.stateFits d
    let M := compile (returningOracleWalk L)
    let s := encode (returningOracleWalkAt L origin t)
    ∃ (as : List (Fin 2)) (u : ℕ→Symbol) (zs : List (Row C)), as.length≤4*oracleWalkDebit L n m b w width fuel ∧
      Within M x (2*(origin+1+C*width)+1) s as ∧
      read (unboundedStep M x) s as=encode (alignedAt AcceptReturn.returnPC 0 origin u) ∧
      WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker ∧ WalkKeeps L ws zs :=
  compiled_returning_walk_framed_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g p fuel t ws bank hl hRows hr hWalk

theorem compiled_returning_walk {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (hWalk : Walk (adjacencyStep (ordinalEdge d)) g fuel p) :
    let x := raw geom.stateFits d
    let M := compile (returningOracleWalk L)
    let s := encode (returningOracleWalkAt L origin t)
    ∃ (as : List (Fin 2)) (u : ℕ→Symbol) (zs : List (Row C)), as.length≤4*oracleWalkDebit L n m b w width fuel ∧
      Within M x (2*(origin+1+C*width)+1) s as ∧
      read (unboundedStep M x) s as=encode (alignedAt AcceptReturn.returnPC 0 origin u) ∧
      WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker := by
  obtain ⟨as,u,zs,hTime,hSpace,hTrace,hBank,hLeft,hData,hRight,_⟩ :=
    compiled_returning_walk_framed L origin geom d g p fuel t ws bank hl hRows hr hWalk
  exact ⟨as,u,zs,hTime,hSpace,hTrace,hBank,hLeft,hData,hRight⟩


end P13.Diagnostics.Indexed.PhysicalAdapter
