import P13.PhysicalCounting.OracleWalkLocal
import P13.PhysicalCounting.OracleWalkSemantics

/-! Bank invariants for the four-site physical walk. Static
dimension registers are separated from mutable current, fuel,
candidate and range scratch columns. The bank need not have
canonical scratch contents between calls. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def OracleWalkLayout.mutables {C : ℕ} (L : OracleWalkLayout C) : List (Fin C) :=
  [L.current,L.guess,L.rangeScratch,L.fuel]

def OracleWalkLayout.seedConstants {C : ℕ} (_L : OracleWalkLayout C) (S : SeedSources C) (n m b : ℕ) :
    List (Fin C×ℕ) :=
  [(S.zero,0),(S.one,1),(S.states,n),(S.alphabet,m),(S.fuelRadix,b+1)]

def OracleWalkLayout.constants {C : ℕ} (L : OracleWalkLayout C) (n m b w : ℕ) :
    List (Fin C×ℕ) :=
  [(L.vertexCount,vertexWidth n m b),(L.edge.zero,0),(L.edge.one,1),(L.edge.two,2),
   (L.edge.full,b),(L.edge.width,w),(L.edge.alphabet,m),(L.edge.stride,m*w)] ++
   L.seedConstants L.seedOld n m b ++ L.seedConstants L.seedNew n m b

structure OracleWalkGeometry {C : ℕ} (L : OracleWalkLayout C) (n m b w width : ℕ) : Prop where
  protect : L.edge.protect
  entryProtect : ∀ k∈L.edge.entryLayout.sources,k∉Set.range L.edge.e
  disjoint : Disjoint (Set.range L.edge.left) (Set.range L.edge.right)
  prevL : L.edge.prev∉Set.range L.edge.left
  prevR : L.edge.prev∉Set.range L.edge.right
  fixedEdge : ∀ k∈L.edge.callerConsts,k∉Set.range L.edge.left ∧ k∉Set.range L.edge.right ∧ k≠L.edge.prev
  seedProtect : ∀ k∈L.seedOld.cols ++ L.seedNew.cols,k∉Set.range L.edge.left ∧ k∉Set.range L.edge.right
  oldReg : L.seedOld.ordinal=L.current
  newReg : L.seedNew.ordinal=L.guess
  constantsSafe : ∀ kv∈L.constants n m b w,OutsideEdgeWork L.edge kv.1 ∧ kv.1∉L.mutables
  currentSafe : OutsideEdgeWork L.edge L.current
  guessSafe : OutsideEdgeWork L.edge L.guess
  fuelSafe : OutsideEdgeWork L.edge L.fuel
  goalSafe : OutsideEdgeWork L.edge L.goal
  goalStable : L.goal∉L.mutables
  distinct : L.mutables.Nodup
  stateFits : n≤2^w
  widthPos : 0<w
  widthFits : w<width
  tableFits : n*(m*w)<2^width

def OracleWalkLayout.fixedBank {C : ℕ} (L : OracleWalkLayout C) (n m b w : ℕ)
    (ws : List (Row C)) : Prop :=
  ∀ kv∈L.constants n m b w, value (column kv.1 ws)=kv.2

theorem OracleWalkLayout.fixed_transport {C : ℕ} (L : OracleWalkLayout C) (n m b w : ℕ)
    (ws zs : List (Row C)) (h : L.fixedBank n m b w ws)
    (frame : ∀ kv∈L.constants n m b w,column kv.1 zs=column kv.1 ws) :
    L.fixedBank n m b w zs :=
  fun kv hk => (congrArg value (frame kv hk)).trans (h kv hk)

def WalkSite.site {Q : Type*} : WalkSite Q→Fin 4
  | .count .. => 0
  | .choose .. => 1
  | .move .. => 2
  | .finish .. => 3

def WalkSite.current {Q : Type*} : WalkSite Q→Q
  | .count _ p _ | .choose _ p _ | .move _ p _ _ | .finish _ p => p

def WalkSite.goal {Q : Type*} : WalkSite Q→Q
  | .count g _ _ | .choose g _ _ | .move g _ _ _ | .finish g _ => g

def WalkSite.fuel {Q : Type*} : WalkSite Q→ℕ
  | .count _ _ k | .choose _ _ k | .move _ _ _ k => k
  | .finish .. => 0

def WalkSite.extra {C v : ℕ} (L : OracleWalkLayout C) (ws : List (Row C)) :
    WalkSite (Fin v)→Prop
  | .count .. | .finish .. => True
  | .choose _ _ f => 0<f
  | .move _ _ a f => 0<f ∧ value (column L.guess ws)=a.val

structure WalkBank {C v : ℕ} (L : OracleWalkLayout C) (n m b w width : ℕ)
    (s : WalkSite (Fin v)) (ws : List (Row C)) : Prop where
  length : ws.length=width
  fixed : L.fixedBank n m b w ws
  current : value (column L.current ws)=s.current.val
  goal : value (column L.goal ws)=s.goal.val
  fuel : value (column L.fuel ws)=s.fuel
  extra : s.extra L ws

def oracleWalkStateOn {C n m w b width N : ℕ} (L : OracleWalkLayout C) (origin : ℕ) :
    WalkSite (Fin (vertexWidth n m b))→Fin 4→Config L.control N→Prop :=
  fun s p cfg => ∃ (t : ℕ→Symbol) (ws : List (Row C)),
    p=s.site ∧ cfg=oracleWalkAt L p origin t ∧
    WalkBank L n m b w width s ws ∧ t origin=marker ∧
    Rows t (origin+1) ws ∧ t (origin+1+C*width)=marker

abbrev oracleWalkState {C n m w b width : ℕ} (L : OracleWalkLayout C) (origin : ℕ) :
    WalkSite (Fin (vertexWidth n m b))→Fin 4→Config L.control (n*(m*w))→Prop :=
  oracleWalkStateOn (w:=w) (width:=width) L origin

theorem seed_ready_old {C n m b w width : ℕ} {L : OracleWalkLayout C}
    (geom : OracleWalkGeometry L n m b w width) (ws : List (Row C))
    (hFixed : L.fixedBank n m b w ws) (p : Fin (vertexWidth n m b))
    (hp : value (column L.current ws)=p.val) : SeedBankReady L.seedOld p ws := by
  constructor
  · exact hFixed (L.seedOld.zero,0) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · exact hFixed (L.seedOld.one,1) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · exact hFixed (L.seedOld.states,n) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · exact hFixed (L.seedOld.alphabet,m) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · exact hFixed (L.seedOld.fuelRadix,b+1) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · rw [geom.oldReg]; exact hp

theorem seed_ready_new {C n m b w width : ℕ} {L : OracleWalkLayout C}
    (geom : OracleWalkGeometry L n m b w width) (ws : List (Row C))
    (hFixed : L.fixedBank n m b w ws) (p : Fin (vertexWidth n m b))
    (hp : value (column L.guess ws)=p.val) : SeedBankReady L.seedNew p ws := by
  constructor
  · exact hFixed (L.seedNew.zero,0) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · exact hFixed (L.seedNew.one,1) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · exact hFixed (L.seedNew.states,n) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · exact hFixed (L.seedNew.alphabet,m) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · exact hFixed (L.seedNew.fuelRadix,b+1) (by simp [OracleWalkLayout.constants, OracleWalkLayout.seedConstants])
  · rw [geom.newReg]; exact hp

end P13.Diagnostics.Indexed.PhysicalAdapter
