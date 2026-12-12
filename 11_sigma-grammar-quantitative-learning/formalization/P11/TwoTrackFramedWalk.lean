import P11.TwoTrackWalkTimed
import P11.TwoTrackStrideBank
import P11.TwoTrackAcceptReturn

/-! Expose the verified countdown walk as a returning command on
the even lane of a wider bank. Survey and layer registers can live
in the odd lane, which survives every successful return. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (marker value)
open Wide (Row Rows column)

abbrev coreSize := 3*walkControlSize
abbrev framedSize := RowStride.size (coreSize+1)

def returnWalk : Source (coreSize+1) 2 :=
  AcceptReturn.program (CommandLoop.program walkDriver)

def framedWalk : Source framedSize 2 := PreservedStride.program returnWalk

def framedExit : Fin framedSize → Bool := PreservedStride.exit AcceptReturn.exit

def framedStart {n : ℕ} (aux : ℕ → Symbol) (i : Fin (n+2)) (b : ℕ)
    (tape : ℕ → Symbol) : Config framedSize n :=
  PreservedStride.encode aux (mapConfig leftPC
    (mapConfig (CommandLoop.pc (0 : Fin 3)) (walkStart i b tape)))

def framedResult {n : ℕ} (aux : ℕ → Symbol) (v : Config coreSize n) : Config framedSize n :=
  PreservedStride.encode aux (AcceptReturn.saved v)

theorem virtual_walk_exact {N k : ℕ} (A : Fin N → Fin N → Bool) (s t row goal : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b m : ℕ) (v : ℕ → Symbol) (ws : List (Row C))
    (hl : v b=marker) (hw : Rows v (b+1) ws) (hm : v (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤k) (hcap : Wide.graphSize s t<2^ws.length)
    (hz : value (column zero ws)=0) (hN : value (column dim ws)=N)
    (hrow : value (column rowSlot ws)=row.val) (hgoal : value (column target ws)=goal.val)
    (hfuel : value (column fuel ws)=m) :
    let inp := Wide.graphInput (Wide.graphArc A) s t
    let start := mapConfig (CommandLoop.pc (0 : Fin 3)) (walkStart i b v)
    (∃ w, BoundedTrace (CommandLoop.program walkDriver) inp k start w ∧
      read (step (CommandLoop.program walkDriver) inp) start w=none) ↔
        Walk (Wide.graphDelta A) goal m row := by
  let inp := Wide.graphInput (Wide.graphArc A) s t
  have ht := CommandLoop.compiled_driver_iff (k:=k) walkDriver inp 0 (walkStart i b v)
  dsimp only at ht
  rw [bounded_compile_from_iff] at ht
  exact ht.trans ((countdown_exact_walk_within A s t goal b k m row i v ws hl hw hm hk
    hcap hz hN hrow hgoal hfuel).trans (exact_walk_iff A goal row m))

/-- Every bounded successful return proves a walk, and the decoded
post-return configuration contains the original auxiliary lane
unaltered. Neither unaligned midpoints nor rejected branches return. -/
theorem framed_return_sound {N k : ℕ} (A : Fin N → Fin N → Bool) (s t row goal : Fin N)
    (aux : ℕ → Symbol) (i : Fin (Wide.graphSize s t+2)) (b m : ℕ) (v : ℕ → Symbol)
    (ws : List (Row C)) (hl : v b=marker) (hw : Rows v (b+1) ws)
    (hm : v (b+1+C*ws.length)=marker) (hk : b+1+C*ws.length≤k)
    (hcap : Wide.graphSize s t<2^ws.length) (hz : value (column zero ws)=0)
    (hN : value (column dim ws)=N) (hrow : value (column rowSlot ws)=row.val)
    (hgoal : value (column target ws)=goal.val) (hfuel : value (column fuel ws)=m)
    {out : Config framedSize (Wide.graphSize s t)} {w : List (Fin 2)}
    (h : FirstExit framedWalk (Wide.graphInput (Wide.graphArc A) s t) framedExit (framedStart aux i b v) w out)
    (hs : BoundedTrace framedWalk (Wide.graphInput (Wide.graphArc A) s t) (2*k+1) (framedStart aux i b v) w) :
    Walk (Wide.graphDelta A) goal m row ∧
      ∃ (p : Config coreSize (Wide.graphSize s t)) (a : Fin 2), p≠none ∧
        step (CommandLoop.program walkDriver) (Wide.graphInput (Wide.graphArc A) s t) p a=none ∧
        out=framedResult aux p := by
  let inp := Wide.graphInput (Wide.graphArc A) s t
  let start := mapConfig (CommandLoop.pc (0 : Fin 3)) (walkStart i b v)
  obtain ⟨u,z,hout,_,h₁,h₂⟩ := PreservedStride.first_inverse returnWalk inp AcceptReturn.exit aux
    (mapConfig leftPC start) out w h hs
  have hstart : start≠none := by simp [start,walkStart,mapConfig]
  obtain ⟨pre,a,p,he,hu,hr,hp,ha,ht⟩ :=
    AcceptReturn.to_acceptance (CommandLoop.program walkDriver) inp start u z hstart h₁ h₂
  have hread : read (step (CommandLoop.program walkDriver) inp) start z=none := by
    rw [he,read_append,hr,read_cons,ha,read_nil]
  exact ⟨(virtual_walk_exact A s t row goal i b m v ws hl hw hm hk hcap hz hN hrow hgoal hfuel).mp
    ⟨z,ht,hread⟩,p,a,hp,ha,hout.trans (congrArg (PreservedStride.encode aux) hu)⟩

/-- The existential converse includes a successful time budget. The
original walk works on its same eight-column layout; the ambient
controller can keep another eight columns carrying live values. -/
theorem framed_return_complete {N k : ℕ} (A : Fin N → Fin N → Bool) (s t row goal : Fin N)
    (aux : ℕ → Symbol) (i : Fin (Wide.graphSize s t+2)) (b m : ℕ) (v : ℕ → Symbol)
    (ws : List (Row C)) (hl : v b=marker) (hw : Rows v (b+1) ws)
    (hm : v (b+1+C*ws.length)=marker) (hk : b+1+C*ws.length≤k)
    (hcap : Wide.graphSize s t<2^ws.length) (hz : value (column zero ws)=0)
    (hN : value (column dim ws)=N) (hrow : value (column rowSlot ws)=row.val)
    (hgoal : value (column target ws)=goal.val) (hfuel : value (column fuel ws)=m)
    (h : Walk (Wide.graphDelta A) goal m row) :
    let inp := Wide.graphInput (Wide.graphArc A) s t
    ∃ p w, p≠none ∧ w.length≤2*walkCost (Wide.graphSize s t) ws.length m ∧
      FirstExit framedWalk inp framedExit (framedStart aux i b v) w (framedResult aux p) ∧
      BoundedTrace framedWalk inp (2*k+1) (framedStart aux i b v) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s t
  let start := mapConfig (CommandLoop.pc (0 : Fin 3)) (walkStart i b v)
  have hex := (exact_walk_iff A goal row m).mpr h
  obtain ⟨w,hlen,hs,hr⟩ := countdown_costed A s t goal b (b+1+C*ws.length) hex i v ws
    hl hw hm rfl hcap hz hN hrow hgoal hfuel
  have hstart : start≠none := by simp [start,walkStart,mapConfig]
  obtain ⟨pre,a,tail,p,hw',_,hp,_,he,hb⟩ :=
    AcceptReturn.from_acceptance (CommandLoop.program walkDriver) inp start w hstart (hs.mono hk) hr
  refine ⟨p,PreservedStride.pairs (pre++[a]),hp,?_,PreservedStride.first_pairs AcceptReturn.exit aux he,
    PreservedStride.bounded_pairs aux hb⟩
  rw [PreservedStride.pairs_length,List.length_append,List.length_cons,List.length_nil]
  rw [hw',List.length_append,List.length_cons] at hlen
  omega

theorem framed_result_aux {n : ℕ} (aux : ℕ → Symbol) (v : Config coreSize n) (q : Fin framedSize)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol)
    (h : framedResult aux v=some (some (q,i,j,t))) :
    ∀ p, t (2*p+1)=aux p := by
  rcases v with _ | (_ | ⟨s,x,pos,tape⟩)
  · cases h
  · cases h
  · change PreservedStride.encode aux (AcceptReturn.saved (some (some (s,x,pos,tape))))=some (some (q,i,j,t)) at h
    simp [PreservedStride.encode,AcceptReturn.saved,mapConfig,RowStride.active] at h
    rcases h with ⟨_,_,_,rfl⟩
    exact PreservedStride.weave_odd tape aux

end P11.Complexity.WorkTape.TwoTrack.Outgoing
