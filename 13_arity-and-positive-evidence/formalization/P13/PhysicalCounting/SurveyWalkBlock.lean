import P13.PhysicalCounting.OracleWalkReturnBank

/-! Put the exact returning walk in the format consumed by a
nondeterministic survey dispatcher. A reported return is a positive
walk witness; a failing branch cannot halt the enclosing verifier. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)
open TwoTrack.CommandLoop

def surveyWalkBlock {C : ℕ} (L : OracleWalkLayout C) : Block 2 2 where
  controls := 4*L.control+1
  source := returningOracleWalk L
  returned p := if AcceptReturn.exit p then some 1 else none

@[simp] theorem survey_walk_block_exit {C : ℕ} (L : OracleWalkLayout C) :
    (surveyWalkBlock L).exit=AcceptReturn.exit := by
  funext p
  change (if AcceptReturn.exit p then (some (1 : Fin 2)) else none).isSome=AcceptReturn.exit p
  cases AcceptReturn.exit p <;> rfl

theorem survey_walk_block_at {C n : ℕ} (L : OracleWalkLayout C) (b : ℕ) (t : ℕ→Symbol) :
    blockAt (n:=n) (surveyWalkBlock L).source b t=returningOracleWalkAt L b t := rfl

theorem returning_never_halts_directly {q n c : ℕ} (M : Source q c) (x : Fin n→Bool)
    (s : Config (q+1) n) (a : Fin c) (h : s≠none) :
    TwoTrack.step (AcceptReturn.program M) x s a≠none := by
  rcases s with _|(_|⟨pc,i,j,t⟩)
  · exact (h rfl).elim
  · simp [TwoTrack.step]
  · cases hp : (finSumFinEquiv (m:=q) (n:=1)).symm pc with
    | inl p =>
      cases ho : M.action p (readInput x i) (t j) a with
      | accept => simp [TwoTrack.step,AcceptReturn.program,hp,ho,move,moveNat]
      | reject => simp [TwoTrack.step,AcceptReturn.program,hp,ho,mapOp]
      | next u v di dj =>
        cases hi : move di i <;> cases hj : moveNat dj j <;>
          simp [TwoTrack.step,AcceptReturn.program,hp,ho,mapOp,hi,hj]
    | inr p => simp [TwoTrack.step,AcceptReturn.program,hp,move,moveNat]

theorem survey_walk_block_no_direct {C n : ℕ} (L : OracleWalkLayout C)
    (x : Fin n→Bool) (b : ℕ) (t : ℕ→Symbol) (as : List (Fin 2))
    (h : BeforeExit (surveyWalkBlock L).source x (surveyWalkBlock L).exit
      (blockAt (surveyWalkBlock L).source b t) as none) : False := by
  have replay := h.replay
  change read (TwoTrack.step (returningOracleWalk L) x) (returningOracleWalkAt L b t) as=none at replay
  have noAccept (s : Config (4*L.control+1) n) (hs : s≠none) :
      read (TwoTrack.step (returningOracleWalk L) x) s as≠none := by
    clear h replay
    induction as generalizing s with
    | nil => exact hs
    | cons a as ih => exact ih _ (returning_never_halts_directly _ x s a hs)
  exact noAccept _ (by intro h; cases h) replay

theorem survey_walk_block_sound_on {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (4*L.control+1) N) (as : List (Fin 2))
    (hE : FirstExit (surveyWalkBlock L).source x (surveyWalkBlock L).exit
      (blockAt (surveyWalkBlock L).source origin t) as v)
    (hB : BoundedTrace (surveyWalkBlock L).source x (origin+1+C*width)
      (blockAt (surveyWalkBlock L).source origin t) as) :
    Walk (adjacencyStep (ordinalEdge d)) g fuel p ∧
    ∃ (u : ℕ→Symbol) (zs : List (Row C)),
      v=alignedAt AcceptReturn.returnPC 0 origin u ∧ WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker ∧ WalkKeeps L ws zs := by
  rw [survey_walk_block_exit,survey_walk_block_at] at hE
  exact ⟨returning_walk_sound_on L origin geom d x hx g p fuel t ws bank hl hRows hr v as hE hB,
    returning_walk_preserves_columns_on L origin geom d x hx g p fuel t ws bank hl hRows hr v as hE hB⟩

theorem survey_walk_block_sound {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (4*L.control+1) (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (surveyWalkBlock L).source (raw geom.stateFits d) (surveyWalkBlock L).exit
      (blockAt (surveyWalkBlock L).source origin t) as v)
    (hB : BoundedTrace (surveyWalkBlock L).source (raw geom.stateFits d) (origin+1+C*width)
      (blockAt (surveyWalkBlock L).source origin t) as) :
    Walk (adjacencyStep (ordinalEdge d)) g fuel p ∧
    ∃ (u : ℕ→Symbol) (zs : List (Row C)),
      v=alignedAt AcceptReturn.returnPC 0 origin u ∧ WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker ∧ WalkKeeps L ws zs :=
  survey_walk_block_sound_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g p fuel t ws bank hl hRows hr v as hE hB

theorem survey_walk_block_report_on {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (hWalk : Walk (adjacencyStep (ordinalEdge d)) g fuel p) :
    ∃ u zs, Block.Report (surveyWalkBlock L) x (origin+1+C*width)
       origin t 1 origin u (oracleWalkDebit L n m b w width fuel+1) ∧
      WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker ∧ WalkKeeps L ws zs := by
  obtain ⟨v,as,hTime,hE,hB⟩ := returning_walk_complete_on L origin geom d x hx g p fuel t ws bank hl hRows hr hWalk
  obtain ⟨u,zs,rfl,hBank,hLeft,hData,hEnd,hFrame⟩ :=
    returning_walk_preserves_columns_on L origin geom d x hx g p fuel t ws bank hl hRows hr v as hE hB
  refine ⟨u,zs,⟨AcceptReturn.returnPC,as,?_,hB,?_,by omega⟩,hBank,hLeft,hData,hEnd,hFrame⟩
  · rw [survey_walk_block_exit,survey_walk_block_at]
    exact hE
  · change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]

theorem survey_walk_block_report {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (hWalk : Walk (adjacencyStep (ordinalEdge d)) g fuel p) :
    ∃ u zs, Block.Report (surveyWalkBlock L) (raw geom.stateFits d) (origin+1+C*width)
       origin t 1 origin u (oracleWalkDebit L n m b w width fuel+1) ∧
      WalkBank L n m b w width (.finish g g) zs ∧
      u origin=marker ∧ Rows u (origin+1) zs ∧ u (origin+1+C*width)=marker ∧ WalkKeeps L ws zs :=
  survey_walk_block_report_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g p fuel t ws bank hl hRows hr hWalk

end P13.Diagnostics.Indexed.PhysicalAdapter
