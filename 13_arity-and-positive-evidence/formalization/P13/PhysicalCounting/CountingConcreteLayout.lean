import P13.PhysicalCounting.CountingLayerLoop

/-! Concrete column allocation for the complete prepared counting program.
The 128-column stride can be created by the blank input-length initializer.
Only numeric capacities depend on the supplied table dimensions. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide

namespace DiagnosticColumns

abbrev stridePower : ℕ := 7
abbrev size : ℕ := 2^stridePower

private def interval (r o : ℕ) (h : o+r≤size) : Fin r↪Fin size :=
  ⟨fun j => ⟨o+j.val,by have := j.isLt; omega⟩,
    fun j k e => Fin.ext (by
      have he := congrArg Fin.val e
      change o+j.val=o+k.val at he
      omega)⟩

private theorem in_interval {r o : ℕ} {h : o+r≤size} {k : Fin size}
    (hk : k∈Set.range (interval r o h)) : o≤k.val ∧ k.val<o+r := by
  obtain ⟨j,rfl⟩ := hk
  have hj := j.isLt
  change o≤o+j.val ∧ o+j.val<o+r
  omega

def edge : RunningEdgeLayout size :=
  ⟨interval 16 28 (by decide),interval 14 0 (by decide),interval 14 14 (by decide),
    44,45,46,47,48,49,50,51,52⟩

def walk : OracleWalkLayout size :=
  ⟨edge,⟨44,45,53,50,54,55⟩,⟨44,45,53,50,54,56⟩,60,55,56,57,58,59⟩

def survey : OrdinalSurveyLayout size := ⟨walk,62,63,64,65,66⟩
def flagged : FlaggedSurveyLayout size := ⟨survey,67,68,.stutteringNeighbour⟩
def round : CountingRoundLayout size := ⟨flagged,69⟩
def layerLayout : CountingLayerLayout size := ⟨round,70,71⟩

private theorem lr_disjoint : Disjoint (Set.range edge.left) (Set.range edge.right) := by
  apply Set.disjoint_left.mpr
  intro k hL hR
  have hhL := in_interval (h:=by decide) hL
  have hhR := in_interval (h:=by decide) hR
  omega

private theorem hi_bounds {k : Fin size} (hk : 44≤k.val) :
    k∉Set.range edge.left ∧ k∉Set.range edge.right ∧ k∉Set.range edge.e := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> have := in_interval (h:=by decide) h <;> omega

private theorem outside {k : Fin size} (hk : 44≤k.val) (hp : k≠48) (ho : k≠52) :
    OutsideEdgeWork edge k :=
  ⟨(hi_bounds hk).1,(hi_bounds hk).2.1,(hi_bounds hk).2.2,hp,ho⟩

private theorem not_work {k : Fin size} (hk : k.val<28 ∨ 44≤k.val) :
    k∉Set.range edge.e := by
  intro h
  have := in_interval (h:=by decide) h
  omega

private theorem left_below (j : Fin 14) : (edge.left j).val<28 := by
  change 0+j.val<28
  have := j.isLt
  omega

private theorem right_below (j : Fin 14) : (edge.right j).val<28 := by
  change 14+j.val<28
  have := j.isLt
  omega

private theorem query_protect : edge.protect := by
  unfold RunningEdgeLayout.protect
  intro k hk
  apply not_work
  simp only [RunningEdgeLayout.query, TableQueryLayout.sources, List.mem_cons,List.mem_nil_iff,
    or_false,if_true,if_false,Bool.false_eq_true] at hk
  rcases hk with (he|he|he|he|he|he|he|he|he)|(he|he|he|he|he|he|he|he|he) <;> subst k
  all_goals first
    | exact Or.inl (left_below _)
    | exact Or.inl (right_below _)
    | exact Or.inr (by decide)

private theorem protect_entry : ∀ k∈edge.entryLayout.sources,k∉Set.range edge.e := by
  intro k hk
  apply not_work
  simp only [RunningEdgeLayout.entryLayout,TableQueryLayout.sources,List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with he|he|he|he|he|he|he|he|he <;> subst k
  all_goals first
    | exact Or.inl (right_below _)
    | exact Or.inr (by decide)

private theorem constant_column {n m b w : ℕ} {kv : Fin size×ℕ}
    (h : kv∈walk.constants n m b w) : kv.1∈[60,44,45,46,47,49,50,51,53,54] := by
  simp only [OracleWalkLayout.constants,OracleWalkLayout.seedConstants,walk,edge,List.mem_append,
    List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with
    ((he|he|he|he|he|he|he|he)|(he|he|he|he|he))|(he|he|he|he|he) <;> subst kv <;> dsimp only <;> decide

private theorem fixed_columns {k : Fin size} (h : k∈[60,44,45,46,47,49,50,51,53,54]) :
    OutsideEdgeWork edge k ∧ k∉walk.mutables ∧ k≠walk.goal ∧
    k∉[64,65,67,68,69,70,66,63] := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with he|he|he|he|he|he|he|he|he|he <;> subst k
  all_goals exact ⟨outside (by decide) (by decide) (by decide),by decide⟩

private theorem caller_constants {k : Fin size} (h : k∈edge.callerConsts) :
    k∉Set.range edge.left ∧ k∉Set.range edge.right ∧ k≠edge.prev := by
  have hf : k∈[60,44,45,46,47,49,50,51,53,54] := by
    simp only [RunningEdgeLayout.callerConsts,edge,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with he|he|he|he|he|he|he <;> subst k <;> decide
  exact ⟨(fixed_columns hf).1.1,(fixed_columns hf).1.2.1,(fixed_columns hf).1.2.2.2.1⟩

private theorem protect_seed {k : Fin size} (h : k∈walk.seedOld.cols ++ walk.seedNew.cols) :
    k∉Set.range edge.left ∧ k∉Set.range edge.right := by
  have hh : 44≤k.val := by
    simp only [List.mem_append,SeedSources.cols,walk,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with (he|he|he|he|he|he)|(he|he|he|he|he|he) <;> subst k <;> decide
  exact ⟨(hi_bounds hh).1,(hi_bounds hh).2.1⟩

theorem walkGeometry {n m b w W : ℕ} (hs : n≤2^w) (hw : 0<w)
    (hwW : w<W) (ht : n*(m*w)<2^W) : OracleWalkGeometry walk n m b w W := by
  refine ⟨query_protect,protect_entry,lr_disjoint,(hi_bounds (k:=48) (by decide)).1,
    (hi_bounds (k:=48) (by decide)).2.1,(fun _ h => caller_constants h),
    (fun _ h => protect_seed h),rfl,rfl,?_,?_,?_,?_,?_,by decide,by decide,hs,hw,hwW,ht⟩
  · intro kv hk
    exact ⟨(fixed_columns (constant_column hk)).1,(fixed_columns (constant_column hk)).2.1⟩
  all_goals exact outside (by decide) (by decide) (by decide)

private theorem caller_safety {k : Fin size} (h : k∈survey.caller) :
    OutsideEdgeWork edge k ∧ k∉walk.mutables ∧ k≠walk.goal := by
  simp only [OrdinalSurveyLayout.caller,survey,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with he|he|he|he|he <;> subst k
  all_goals exact ⟨outside (by decide) (by decide) (by decide),by decide⟩

private theorem avoid_reserved {k : Fin size}
    (h : k∉([64,65,67,68,69,70,66,63] : List (Fin size))) :
    k≠64 ∧ k≠65 ∧ k≠67 ∧ k≠68 ∧ k≠69 ∧ k≠70 ∧ k≠66 ∧ k≠63 := by
  simpa only [List.mem_cons,List.mem_nil_iff,not_or,not_false_eq_true,and_true] using h

private theorem readonly_high {k : Fin size} (h : 62≤k.val)
    (h1 : k≠64) (h2 : k≠65) (h3 : k≠68) : ReadOnlySurveyCol flagged k := by
  refine ⟨outside (by omega) (by intro e; rw [e] at h; exact (by decide : ¬62≤(48 : Fin size).val) h)
    (by intro e; rw [e] at h; exact (by decide : ¬62≤(52 : Fin size).val) h),?_,?_,h1,h2,h3⟩
  · simp only [flagged,survey,walk,OracleWalkLayout.mutables,List.mem_cons,List.mem_nil_iff,or_false]
    intro he
    rcases he with he|he|he|he <;> subst k <;> exact absurd h (by decide)
  · intro he
    change k=59 at he
    subst k
    exact absurd h (by decide)

theorem layerGeometry {n m b w W : ℕ} (hs : n≤2^w) (hw : 0<w)
    (hwW : w<W) (ht : n*(m*w)<2^W) (hv : vertexWidth n m b<2^W) :
    CountingLayerGeometry layerLayout n m b w W := by
  have F (kv : Fin size×ℕ) (h : kv∈walk.constants n m b w) :=
    fixed_columns (constant_column h)
  have gOrd : OrdinalSurveyGeometry survey n m b w W :=
    ⟨walkGeometry hs hw hwW ht,by decide,(fun _ h => caller_safety h),
      (fun kv h => (F kv h).2.2.1),hv⟩
  have gScan : SurveyCountGeometry survey n m b w W := ⟨gOrd,fun kv h =>
    let h' := avoid_reserved (F kv h).2.2.2
    ⟨h'.1,h'.2.1⟩⟩
  have gFlag : FlaggedScanGeometry flagged n m b w W := by
    refine ⟨gScan,?_,?_,by decide,by decide,by decide,fun kv h => (avoid_reserved (F kv h).2.2.2).2.2.2.1⟩
    · exact ⟨outside (by decide) (by decide) (by decide),by decide⟩
    · exact ⟨outside (by decide) (by decide) (by decide),by decide⟩
  have gRound : CountingRoundGeometry round n m b w W := by
    refine ⟨gFlag,rfl,readonly_high (by decide) (by decide) (by decide) (by decide),by decide,
      readonly_high (by decide) (by decide) (by decide) (by decide),
      readonly_high (by decide) (by decide) (by decide) (by decide),
      readonly_high (by decide) (by decide) (by decide) (by decide),?_,?_,by decide⟩
    · exact fun kv h => (avoid_reserved (F kv h).2.2.2).2.2.2.2.1
    · exact fun kv h => (avoid_reserved (F kv h).2.2.2).2.2.1
  refine ⟨gRound,⟨readonly_high (by decide) (by decide) (by decide) (by decide),by decide⟩,
    ⟨readonly_high (by decide) (by decide) (by decide) (by decide),by decide⟩,
    by decide,by decide,by decide,?_⟩
  intro kv hk
  have h := avoid_reserved (F kv hk).2.2.2
  exact fun hh => by
    change kv.1∈([70,66,63,67,69] : List (Fin size)) at hh
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
    rcases hh with hh|hh|hh|hh|hh
    · exact h.2.2.2.2.2.1 hh
    · exact h.2.2.2.2.2.2.1 hh
    · exact h.2.2.2.2.2.2.2 hh
    · exact h.2.2.1 hh
    · exact h.2.2.2.2.1 hh

end DiagnosticColumns
end P13.Diagnostics.Indexed.PhysicalAdapter
