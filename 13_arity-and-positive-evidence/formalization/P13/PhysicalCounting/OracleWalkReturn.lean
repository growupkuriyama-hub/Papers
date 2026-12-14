import P13.PhysicalCounting.OracleWalkMeter
import P13.PhysicalCounting.TwoTrackAcceptReturn

/-! Turn the prepared physical walk recognizer into an actual returning
subroutine, without recomputing the witness or changing tape data at return. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def returningOracleWalk {C : ℕ} (L : OracleWalkLayout C) :
    Source (4*L.control+1) 2 :=
  AcceptReturn.program (CommandLoop.program (oracleWalkDriver L))

def returningOracleWalkAt {C n : ℕ} (L : OracleWalkLayout C) (origin : ℕ) (t : ℕ→Symbol) :
    Config (4*L.control+1) n :=
  mapConfig leftPC (mapConfig (pc (0 : Fin 4)) (oracleWalkAt L 0 origin t))

theorem returning_walk_sound_on {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (4*L.control+1) N) (as : List (Fin 2))
    (hE : FirstExit (returningOracleWalk L) x AcceptReturn.exit
      (returningOracleWalkAt L origin t) as v)
    (hB : BoundedTrace (returningOracleWalk L) x (origin+1+C*width)
      (returningOracleWalkAt L origin t) as) :
      Walk (adjacencyStep (ordinalEdge d)) g fuel p := by
  let D := oracleWalkDriver L
  let s : Config (4*L.control) N := mapConfig (pc (0 : Fin 4)) (oracleWalkAt L 0 origin t)
  obtain ⟨ys,a,last,hY,_,hR,_,hA,hTrace⟩ :=
    AcceptReturn.to_acceptance (CommandLoop.program D) x s v as (by dsimp [s,oracleWalkAt]; intro h; cases h) hE hB
  have hAccept : read (TwoTrack.step (CommandLoop.program D) x) s as=none := by
    rw [hY,read_append,hR,read_cons,hA,read_nil]
  exact (compiled_oracle_countdown_walk_on L origin geom d x hx g p fuel t ws bank hl hRows hr).mp
    ⟨expand as,hTrace.expand,by rw [read_expand,hAccept]; rfl⟩

theorem returning_walk_sound {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (4*L.control+1) (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (returningOracleWalk L) (raw geom.stateFits d) AcceptReturn.exit
      (returningOracleWalkAt L origin t) as v)
    (hB : BoundedTrace (returningOracleWalk L) (raw geom.stateFits d) (origin+1+C*width)
      (returningOracleWalkAt L origin t) as) :
      Walk (adjacencyStep (ordinalEdge d)) g fuel p :=
  returning_walk_sound_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g p fuel t ws bank hl hRows hr v as hE hB

theorem returning_walk_complete_on {C n m w b width N : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (hWalk : Walk (adjacencyStep (ordinalEdge d)) g fuel p) :
    ∃ v as, as.length≤oracleWalkDebit L n m b w width fuel ∧
      FirstExit (returningOracleWalk L) x AcceptReturn.exit
        (returningOracleWalkAt L origin t) as v ∧
      BoundedTrace (returningOracleWalk L) x (origin+1+C*width)
        (returningOracleWalkAt L origin t) as := by
  let D := oracleWalkDriver L
  let s : Config (4*L.control) N := mapConfig (pc (0 : Fin 4)) (oracleWalkAt L 0 origin t)
  have hState : oracleWalkStateOn (N:=N) (w:=w) (width:=width) L origin (.count g p fuel) 0
      (oracleWalkAt L 0 origin t) := ⟨t,ws,rfl,rfl,bank,hl,hRows,hr⟩
  have he := walk_to_exact_moves _ (fun q : WalkV n m b => by simp [adjacencyStep]) hWalk
  obtain ⟨z,hz,hBound,hAccept⟩ :=
    (oracleWalkRefinementOn L origin geom d x hx).charged_replay hState (oracle_walk_charged L d he)
  obtain ⟨ys,a,rest,last,hY,_,_,_,hE,hB⟩ :=
    AcceptReturn.from_acceptance (CommandLoop.program D) x s z (by dsimp [s,oracleWalkAt]; intro h; cases h) hBound hAccept
  refine ⟨_,ys++[a],?_,hE,hB⟩
  rw [hY] at hz
  simp only [List.length_append,List.length_cons,List.length_singleton,List.length_nil] at hz ⊢
  omega

theorem returning_walk_complete {C n m w b width : ℕ} (L : OracleWalkLayout C)
    (origin : ℕ) (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g p : WalkV n m b) (fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (hWalk : Walk (adjacencyStep (ordinalEdge d)) g fuel p) :
    ∃ v as, as.length≤oracleWalkDebit L n m b w width fuel ∧
      FirstExit (returningOracleWalk L) (raw geom.stateFits d) AcceptReturn.exit
        (returningOracleWalkAt L origin t) as v ∧
      BoundedTrace (returningOracleWalk L) (raw geom.stateFits d) (origin+1+C*width)
        (returningOracleWalkAt L origin t) as :=
  returning_walk_complete_on L origin geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g p fuel t ws bank hl hRows hr hWalk

end P13.Diagnostics.Indexed.PhysicalAdapter
