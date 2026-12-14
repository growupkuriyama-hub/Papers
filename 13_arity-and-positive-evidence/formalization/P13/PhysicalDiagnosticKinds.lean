import P13.PhysicalRunningGuardDispatch

/-! Decode only the two reserved kinds before any mixed-radix
operations. The four possible route jobs are: no edge, entry via a
start vertex, exit to the accept vertex, or a pair of running vertices.
The right-side starting vertex can never be a successor. -/
namespace P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

inductive VertexRoute
  | deny | entry | finish | inner
  deriving DecidableEq

def kindRoute : RankKind→RankKind→VertexRoute
  | .rejecting,.active => .entry
  | .active,.accepting => .finish
  | .active,.active => .inner
  | _,_ => .deny

def kindGuards {C : ℕ} (old new zero one : Fin C) : GuardTree C VertexRoute :=
  .node [(old,zero,true)] (.leaf .deny)
    (.node [(old,one,true)]
      (.node [(new,zero,true)] (.leaf .deny)
        (.node [(new,one,true)] (.leaf .deny) (.leaf .entry)))
      (.node [(new,zero,true)] (.leaf .finish)
        (.node [(new,one,true)] (.leaf .deny) (.leaf .inner))))

theorem kind_guards_select {C : ℕ} (old new zero one : Fin C) (ws : List (Row C))
    (hZ : value (column zero ws)=0) (hO : value (column one ws)=1) :
    (kindGuards old new zero one).select ws=
      kindRoute (ordinalKind (value (column old ws))) (ordinalKind (value (column new ws))) := by
  simp only [kindGuards,GuardTree.select,registerTest,List.all_cons,List.all_nil,Bool.and_true,
    beq_iff_eq,decide_eq_true_eq,hZ,hO,ordinalKind]
  split
  · rfl
  · split
    · split
      · rfl
      · split <;> rfl
    · split
      · rfl
      · split <;> rfl

theorem kind_guards_ordinal {C n m b : ℕ} (old new zero one : Fin C) (ws : List (Row C))
    (i j : Fin (vertexWidth n m b)) (hI : value (column old ws)=i.val) (hJ : value (column new ws)=j.val)
    (hZ : value (column zero ws)=0) (hO : value (column one ws)=1) :
    (kindGuards old new zero one).select ws=kindRoute
      (diagnosticKind (vertexCodec n m b i)) (diagnosticKind (vertexCodec n m b j)) := by
  rw [kind_guards_select old new zero one ws hZ hO,hI,hJ,diagnostic_ordinal_kind,diagnostic_ordinal_kind]

theorem no_edge_when_kind_denies {n m b : ℕ} (d : Fin n→Fin m→Fin n)
    (u v : Vertex (Fin n) (Fin m) b) (h : kindRoute (diagnosticKind u) (diagnosticKind v)=.deny) :
    enabledIndexed d u v=false := by
  rcases u with _|(_|⟨_,_,_,_⟩) <;> rcases v with _|(_|⟨_,_,_,_⟩) <;>
  first | contradiction | rfl

end P13.Diagnostics.Indexed.TransitionTape
