import P13.PhysicalCounting.OrdinalSurveyCountExact

/-! Comparing the result of a real selected edge move with the
candidate computes the stuttering-edge predicate with no second
oracle query. This is the flag needed by the inductive-counting
round, and is distinct from one more step of the bounded witness. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

theorem adjacency_matches_candidate {v : ℕ} (e : Fin v→Fin v→Bool) (g q : Fin v) :
    adjacencyStep e g q=q ↔ stutteringEdge e g q=true := by
  cases he : e g q <;> simp [adjacencyStep,stutteringEdge,he]

def surveyRoundMove {C : ℕ} (L : OracleWalkLayout C) : AlignedRoutine :=
  seededWalkMove L.edge L.seedOld L.seedNew L.current L.guess

def surveyRoundMoveDebit {C : ℕ} (L : OracleWalkLayout C) (n m b w width : ℕ) : ℕ :=
  seedPairCost L.edge.left L.edge.right L.seedOld L.seedNew width+1+
    (rawEdgeGlobalDebit C width n m w b+1+(2*(4*(C*width)+3)+1))

def surveyAlignedBlock (A : AlignedRoutine) : Block 2 2 where
  controls := A.control
  source := singleChoice A.code 2
  returned p := if A.stop p then some 0 else none

theorem survey_aligned_block_blind {n : ℕ} (A : AlignedRoutine) (x : Fin n→Bool)
    (s : Config A.control n) (a d : Fin 2) :
    TwoTrack.step (surveyAlignedBlock A).source x s a=TwoTrack.step (surveyAlignedBlock A).source x s d := by
  rcases s with _|(_|⟨_,_,_,_⟩) <;> rfl

theorem survey_aligned_block_report {n : ℕ} (A : AlignedRoutine) (x : Fin n→Bool)
    (b cap cost : ℕ) (t u : ℕ→Symbol)
    (h : AlignedRun A x 0 (b+1) cap cost t u) :
    Block.Report (surveyAlignedBlock A) x cap b t 0 (b+1) u (cost+1) := by
  obtain ⟨pc,as,hTime,hB,hE⟩ := h.trace
  obtain ⟨hE',hB'⟩ := hE.singleChoice hB (0 : Fin 2)
  have hx : (surveyAlignedBlock A).exit=A.stop := by
    funext p
    change (if A.stop p then (some (0 : Fin 2)) else none).isSome=A.stop p
    cases A.stop p <;> rfl
  have he : A.stop pc=true := hE.at_end
  rw [←hx] at hE'
  refine ⟨pc,List.replicate as.length 0,hE',hB',?_,by simpa using Nat.add_le_add_right hTime 1⟩
  change (if A.stop pc then some (0 : Fin 2) else none)=some 0
  simp [he]

theorem survey_round_probe_report_on {C n m b w width N : ℕ} (L : OracleWalkLayout C)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g q : WalkV n m b) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hBank : WalkBank L n m b w width (.finish g g) ws)
    (hCandidate : value (column L.guess ws)=q.val)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let cap := origin+1+C*width
    ∃ u out, AlignedRun (surveyRoundMove L) x 0 (origin+1) cap
        (surveyRoundMoveDebit L n m b w width) t u ∧
      Block.Report (compareBlock L.current L.guess) x cap origin u
        (flagLabel (!(stutteringEdge (ordinalEdge d) g q))) origin u (4*(C*width)+3) ∧
      Rows u (origin+1) out ∧ out.length=width ∧
      u origin=marker ∧ u cap=marker ∧ WalkKeeps L ws out := by
  have hCurrent : value (column L.current ws)=g.val := hBank.current
  have hOne : (L.edge.one,1)∈L.constants n m b w := by simp [OracleWalkLayout.constants]
  obtain ⟨u,out,hMove,hData,hN,hNew,hFrame,hLeft,hRight⟩ :=
    physical_prefix_seeded_walk_move L.edge L.current L.guess g q geom.stateFits d x hx geom.protect geom.entryProtect
      geom.disjoint geom.prevL geom.prevR geom.fixedEdge origin t ws L.seedOld L.seedNew
      (seed_ready_old geom ws hBank.fixed g hCurrent)
      (seed_ready_new geom ws hBank.fixed q hCandidate) geom.seedProtect geom.currentSafe
      geom.guessSafe (geom.constantsSafe _ hOne).1 hCurrent hCandidate
      (hBank.fixed (L.edge.zero,0) (by simp [OracleWalkLayout.constants]))
      (hBank.fixed _ hOne)
      (hBank.fixed (L.edge.two,2) (by simp [OracleWalkLayout.constants]))
      (hBank.fixed (L.edge.full,b) (by simp [OracleWalkLayout.constants]))
      (hBank.fixed (L.edge.width,w) (by simp [OracleWalkLayout.constants]))
      (hBank.fixed (L.edge.alphabet,m) (by simp [OracleWalkLayout.constants]))
      (hBank.fixed (L.edge.stride,m*w) (by simp [OracleWalkLayout.constants]))
      geom.widthPos (by rw [hBank.length]; exact geom.widthFits) (by rw [hBank.length]; exact geom.tableFits)
      hl hw (by rwa [hBank.length])
  have hG : L.guess≠L.current := by
    intro he
    have hh := geom.distinct
    simp [OracleWalkLayout.mutables,he] at hh
  have hQ := (congrArg value (hFrame L.guess geom.guessSafe hG)).trans hCandidate
  have hReport := compare_report L.current L.guess x origin u out hLeft hData
    (by rwa [hN]) le_rfl
  rw [hNew,hQ,hN,hBank.length] at hReport
  have hFlag : decide ((adjacencyStep (ordinalEdge d) g q).val≠q.val)=
      !(stutteringEdge (ordinalEdge d) g q) := by
    have hh : (adjacencyStep (ordinalEdge d) g q).val=q.val ↔
        stutteringEdge (ordinalEdge d) g q=true := by
      rw [←Fin.ext_iff,adjacency_matches_candidate]
    cases he : stutteringEdge (ordinalEdge d) g q with
    | false =>
      have hn : (adjacencyStep (ordinalEdge d) g q).val≠q.val := fun h => by
        have h' := hh.mp h
        rw [he] at h'
        cases h'
      simp [he,hn]
    | true =>
      have hp := hh.mpr he
      simp [he,hp]
  rw [hFlag] at hReport
  rw [hBank.length] at hMove hN hRight
  exact ⟨u,out,hMove,hReport,hData,hN,hLeft,hRight,
    fun k hk hm => hFrame k hk (fun he => hm (by simp [OracleWalkLayout.mutables,he]))⟩

theorem survey_round_probe_report {C n m b w width : ℕ} (L : OracleWalkLayout C)
    (geom : OracleWalkGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (g q : WalkV n m b) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hBank : WalkBank L n m b w width (.finish g g) ws)
    (hCandidate : value (column L.guess ws)=q.val)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.stateFits d
    let cap := origin+1+C*width
    ∃ u out, AlignedRun (surveyRoundMove L) x 0 (origin+1) cap
        (surveyRoundMoveDebit L n m b w width) t u ∧
      Block.Report (compareBlock L.current L.guess) x cap origin u
        (flagLabel (!(stutteringEdge (ordinalEdge d) g q))) origin u (4*(C*width)+3) ∧
      Rows u (origin+1) out ∧ out.length=width ∧
      u origin=marker ∧ u cap=marker ∧ WalkKeeps L ws out :=
  survey_round_probe_report_on L geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g q origin t ws hBank hCandidate hl hw hr

def surveyLoadCandidate {C : ℕ} (L : OracleWalkLayout C) (target : Fin C) : Block 2 2 :=
  arithmeticBlock ⟨.copy,target,L.guess,false⟩

theorem survey_load_candidate {C n m b w width N : ℕ} (L : OracleWalkLayout C)
    (geom : OracleWalkGeometry L n m b w width) (x : Fin N→Bool)
    (target : Fin C) (g q : WalkV n m b) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hBank : WalkBank L n m b w width (.finish g g) ws)
    (hTarget : value (column target ws)=q.val)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    ∃ u out f, Block.Report (surveyLoadCandidate L target) x (origin+1+C*width) origin t
        f origin u (4*(C*width)+3) ∧
      WalkBank L n m b w width (.finish g g) out ∧
      value (column L.guess out)=q.val ∧ Rows u (origin+1) out ∧
      u origin=marker ∧ u (origin+1+C*width)=marker ∧ WalkKeeps L ws out := by
  let op : Wide.Command C := ⟨.copy,target,L.guess,false⟩
  let out := (evaluate .copy target L.guess false ws).2
  obtain ⟨u,hRep,hData,hLeft,hRight⟩ := arithmetic_bank_report op x origin t ws hl hw
    (by rwa [hBank.length])
  rw [hBank.length] at hRep hRight
  have hKeep (k : Fin C) (h : k≠L.guess) : column k out=column k ws :=
    other_column .copy target L.guess k false ws h
  have hc : L.current≠L.guess := fun h => by
    have hh := geom.distinct
    simp [OracleWalkLayout.mutables,h] at hh
  have hf : L.fuel≠L.guess := fun h => by
    have hh := geom.distinct
    simp [OracleWalkLayout.mutables,h] at hh
  have hg : L.goal≠L.guess := fun h => geom.goalStable (by simp [OracleWalkLayout.mutables,h])
  have hB : WalkBank L n m b w width (.finish g g) out := by
    refine ⟨(eval_length ..).trans hBank.length,?_,?_,?_,?_,trivial⟩
    · apply L.fixed_transport n m b w ws out hBank.fixed
      intro kv hk
      exact hKeep kv.1 (fun he => (geom.constantsSafe kv hk).2 (by simp [OracleWalkLayout.mutables,he]))
    · exact (congrArg value (hKeep L.current hc)).trans hBank.current
    · exact (congrArg value (hKeep L.goal hg)).trans hBank.goal
    · exact (congrArg value (hKeep L.fuel hf)).trans hBank.fuel
  have hQ : value (column L.guess out)=q.val := (congrArg value (copy_destination ..)).trans hTarget
  exact ⟨u,out,_,hRep,hB,hQ,hData,hLeft,hRight,fun k _ hk => hKeep k (fun he =>
    hk (by simp [OracleWalkLayout.mutables,he]))⟩

theorem survey_final_match_report {C n m b w width N : ℕ} (L : OracleWalkLayout C)
    (x : Fin N→Bool) (g q : WalkV n m b) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hBank : WalkBank L n m b w width (.finish g g) ws)
    (hCandidate : value (column L.guess ws)=q.val)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    Block.Report (compareBlock L.current L.guess) x (origin+1+C*width) origin t
      (flagLabel (decide (g≠q))) origin t (4*(C*width)+3) := by
  have hCurrent : value (column L.current ws)=g.val := hBank.current
  have hReport := compare_report L.current L.guess x origin t ws hl hw
    (by rwa [hBank.length]) le_rfl
  rw [hBank.length,hCurrent,hCandidate] at hReport
  by_cases he : g=q
  · subst q
    simpa using hReport
  · have hv : g.val≠q.val := fun h => he (Fin.ext h)
    simpa only [decide_eq_true hv,decide_eq_true he] using hReport

/-- Guarding this block on a positive probe implements the OR of
the old one-bit hit flag with that probe. The no-hit arm directly
passes the same tape, so it needs no arithmetic call. -/
def surveySetHitBlock {C : ℕ} (one flag : Fin C) : Block 2 2 :=
  arithmeticBlock ⟨.copy,one,flag,false⟩

theorem survey_set_hit_report {C n : ℕ} (one flag : Fin C) (x : Fin n→Bool)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hOne : value (column one ws)=1)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ u out f, Block.Report (surveySetHitBlock one flag) x (b+1+C*ws.length) b t f b u
        (4*(C*ws.length)+3) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column flag out)=1 ∧
      (∀ k,k≠flag→column k out=column k ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  let op : Wide.Command C := ⟨.copy,one,flag,false⟩
  obtain ⟨u,hRep,hData,hLeft,hRight⟩ := arithmetic_bank_report op x b t ws hl hw hr
  have hSet : value (column flag (evaluate .copy one flag false ws).2)=1 := by
    rw [copy_destination,hOne]
  exact ⟨u,_,_,hRep,hData,eval_length ..,hSet,
    fun k hk => other_column .copy one flag k false ws hk,hLeft,hRight⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
