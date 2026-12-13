import P13.CompletionRunSchedule

/-! The original catalogue, not the reset stage, supplies the
shared context. For each actual reset, its clipped component
residues fill that context and its enlarged heads have genuine
occurrences in the original tested slots. -/
namespace P13.Completion

open P11.FixedTyping P13.MCFG P13.MCFG.Record P13.MCFG.TreeFrame
variable {A S T : Type*} {d : ℕ} {x : Tuple A d}

private theorem textIds {h : ℕ} (w : Word A) :
    headIds (textTokens (h:=h) w)=[] := by
  have go : ∀ cs : List A, headIds (cs.map (Token.letter : A → Token A h))=[] := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => exact ih
  exact go w.toList

private theorem event_heads (ls : List (RunEvent x)) :
    headIds (ls.flatMap RunEvent.tape)=
      (ls.filterMap RunEvent.selected).flatMap (fun r => headIds r.interior) := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,headIds_append,ih]
    cases p with
    | frozen w =>
      change headIds (textTokens w)++_ = _
      rw [textIds,List.nil_append]
      rfl
    | live r =>
      have hL := noComponent_iff_ids_nil.mp r.leading.noHoles
      have hR := noComponent_iff_ids_nil.mp r.trailing.noHoles
      change headIds (r.leading.row++r.interior++r.trailing.row)++_ =
        headIds r.interior++_
      rw [headIds_append,headIds_append,hL,hR,List.nil_append,List.append_nil]
      rfl

theorem SegmentsTape.original_component_ids {ps : List (MarkedSegment A T)}
    (P : SegmentsTape x ps) :
    headIds P.rows.flatten=P.selected.flatMap (fun r => headIds r.interior) := by
  rw [←P.flat_events,event_heads,P.event_ids]

private theorem holeCount_ids (i : Fin d) (ps : Row A d) :
    holeCount i ps=(headIds ps).count i := by
  induction ps with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | letter a => exact ih
    | hole j =>
      change (j::((zs.filterMap fun z => match z with | .letter _ => none | .hole k => some k))).count i =
        (j::headIds zs).count i
      simp only [List.count_cons]
      exact congrArg (fun n => n+(if (j == i)=true then 1 else 0)) ih

structure StageLayout {ps : List (MarkedSegment A T)} (P : SegmentsTape x ps) (n : ℕ) where
  startWord : Word A
  entry : Fin (n+1) → TouchedRun x × Word A
  names : (List.ofFn fun i => (entry i).1)=P.selected
  raw : ∀ y : Tuple A d,
    spelling y P.rows.flatten=startWord*(List.ofFn fun i => (entry i).1.raw y*(entry i).2).prod

def StageLayout.blocks {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps} {n : ℕ}
    (F : StageLayout P n) : Tuple A (n+1) := fun i => (F.entry i).1.block

def StageLayout.frame {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps} {n : ℕ}
    (F : StageLayout P n) : RunFrame A n d :=
  RunFrame.protected (textTokens F.startWord) F.blocks (fun i =>
    (F.entry i).1.interior ++ textTokens ((F.blocks i).val*(F.entry i).2))

theorem StageLayout.arity {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps} {n : ℕ}
    (F : StageLayout P n) : P.selected.length=n+1 := by
  simpa only [List.length_ofFn] using (congrArg List.length F.names).symm

theorem StageLayout.entry_names {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps} {n : ℕ}
    (F : StageLayout P n) (i : Fin (n+1)) :
    (F.entry i).1=P.selected.get (Fin.cast F.arity.symm i) := by
  have he := congrArg (fun ls : List (TouchedRun x) => ls[i.val]?) F.names
  change (List.ofFn (fun j => (F.entry j).1))[i.val]?=P.selected[i.val]? at he
  rw [List.getElem?_ofFn,dif_pos i.isLt,List.getElem?_eq_getElem (by rw [F.arity]; exact i.isLt)] at he
  exact Option.some.inj he

theorem exists_stageLayout {ps : List (MarkedSegment A T)} (P : SegmentsTape x ps)
    {n : ℕ} (h : P.selected.length=n+1) : Nonempty (StageLayout P n) := by
  let C := foldSchedule P.events
  have hn := (P.common_schedule x).1
  change C.2.map Prod.fst=P.selected at hn
  have hc : C.2.length=n+1 := by
    have he := congrArg List.length hn
    rw [List.length_map,h] at he
    exact he
  let entry (i : Fin (n+1)) := C.2.get (Fin.cast hc.symm i)
  have he : List.ofFn entry=C.2 := by
    apply List.ext_getElem (by simp [hc])
    intro i hi hj
    rw [List.getElem_ofFn]
    rfl
  refine ⟨⟨C.1,entry,?_,?_⟩⟩
  · have hm := congrArg (List.map Prod.fst) he
    simp only [List.map_ofFn,Function.comp_def] at hm
    exact hm.trans hn
  · intro y
    have hm := congrArg (List.map fun p : TouchedRun x × Word A => p.1.raw y*p.2) he
    simp only [List.map_ofFn,Function.comp_def] at hm
    rw [hm]
    exact (P.common_schedule y).2

abbrev StageLayout.Plans {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps} {n : ℕ}
    (F : StageLayout P n) {y : Tuple A d} (sp : SpanFilling x y) (D : ℕ) :=
  ∀ i,
    RunTapePlan (F.entry i).1.block ((F.entry i).1.extra+6) D (4*(F.entry i).1.block.val.length)
      sp (F.entry i).1.interior

theorem StageLayout.plans_exist {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps} {n : ℕ}
    (F : StageLayout P n) {y : Tuple A d} (sp : SpanFilling x y) (D : ℕ)
    (bounds : ∀ i, (F.entry i).1.block.val.length≤D) : Nonempty (F.Plans sp D) := by
  classical
  refine ⟨fun i => Classical.choice ?_⟩
  exact interior_tape_plan _ _ _ (bounds i) sp _ (F.entry i).1.interior_word

private theorem flatten_token_map (rs : List (List (Retained A d))) :
    rs.flatten.map Retained.token=(rs.map (List.map Retained.token)).flatten := by
  induction rs with
  | nil => rfl
  | cons p ps ih => simp only [List.flatten_cons,List.map_append,List.map_cons,ih]

private theorem ids_flatten (rs : List (Row A d)) :
    headIds rs.flatten=(rs.map headIds).flatten := by
  induction rs with
  | nil => rfl
  | cons p ps ih => simp only [List.flatten_cons,headIds_append,List.map_cons,ih]

private theorem tape_count {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps} {n : ℕ}
    (F : StageLayout P n) {y : Tuple A d} {sp : SpanFilling x y} {D : ℕ}
    (plans : F.Plans sp D) (j : Fin d) :
    holeCount j (((List.ofFn fun i => (plans i).retained).flatten).map Retained.token)=
      holeCount j P.rows.flatten := by
  rw [holeCount_ids,holeCount_ids,flatten_token_map,List.map_ofFn,ids_flatten,List.map_ofFn]
  have he : (List.ofFn fun i => headIds ((plans i).retained.map Retained.token))=
      List.ofFn (fun i => headIds (F.entry i).1.interior) := by
    apply congrArg List.ofFn
    funext i
    rw [(plans i).tokens]
  simp only [Function.comp_def]
  rw [he,P.original_component_ids,←F.names]
  simp only [List.flatMap,List.map_ofFn,Function.comp_def]

theorem StageLayout.stage_exists {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps}
    {n M : ℕ} (F : StageLayout P n) {y : Tuple A d} {sp : SpanFilling x y} {D : ℕ}
    (plans : F.Plans sp D) (once : ∀ j, holeCount j P.rows.flatten=1)
    (mass : (∑ i, spanMass (sp.spans i))≤M) :
    ∃ Y : RunStage F.frame,
      Y.raw=spelling y P.rows.flatten ∧
      (∑ i, (Y.residues i).val.length)≤M+3*D*(M+d) ∧
      ∀ i, Y.extra i≤(F.entry i).1.extra+1 := by
  let all := (List.ofFn fun i => (plans i).retained).flatten
  have bound (p : Retained A d) (hp : p∈all) : p.bounded D sp := by
    obtain ⟨row,hr,hm⟩ := List.mem_flatten.mp hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact (plans i).budget p hm
  obtain ⟨res,hres,spell⟩ := bounded_retained_tuple sp all D M
    (fun i => (tape_count F plans i).trans (once i)) bound mass
  have hpiece (i : Fin (n+1)) : spelling res (F.entry i).1.interior=
      body (F.blocks i).val false (plans i).band.cells := by
    have hs := spell (plans i).retained (fun p hp =>
      List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hp⟩)
    rw [(plans i).tokens,←(plans i).clipped] at hs
    exact hs
  let Y : RunStage F.frame :=
    ⟨res,fun i => (plans i).band.cells,fun i => (F.entry i).2,fun i => by
      change spelling res (textTokens ((F.blocks i).val^3)++
        ((F.entry i).1.interior++textTokens ((F.blocks i).val*(F.entry i).2)))=_
      rw [spelling_append,spelling_append,textTokens_spelling,textTokens_spelling,hpiece]
      simp only [StageLayout.frame,RunFrame.protected,mul_assoc]⟩
  refine ⟨Y,?_,hres,fun i => (plans i).head_fits⟩
  rw [F.raw]
  change spelling res (textTokens F.startWord)*_ = _
  rw [textTokens_spelling]
  congr 1
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  change ((RunRow.mk (F.blocks i) (plans i).band.cells).render true)*(F.entry i).2 =
    (F.entry i).1.raw y*(F.entry i).2
  change (F.blocks i).val^1*(F.blocks i).val^3*
    body (F.blocks i).val true (plans i).band.cells*(F.blocks i).val*(F.entry i).2=_
  rw [pow_one,StageLayout.blocks,(plans i).raw,TouchedRun.raw]
  have hp : (F.entry i).1.block.val*(F.entry i).1.block.val^3=(F.entry i).1.block.val^4 := (pow_succ' _ 3).symm
  rw [hp]

section
variable [Semigroup S] [Semigroup T]

theorem StageLayout.stage_occurrence {ps : List (MarkedSegment A T)} {P : SegmentsTape x ps}
    {n : ℕ} (F : StageLayout P n) (Y : RunStage F.frame)
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (D : ℕ) (ok : ∀ z∈ps, z.OK s t D)
    (fit : ∀ i, Y.extra i≤(F.entry i).1.extra+1) :
    Nonempty (Occurrence t (ps.map MarkedSegment.atom) (markedWord ps) (heads F.blocks Y.extra)) :=
  P.catalogue_occurs s t D ok F.arity (fun i => congrArg TouchedRun.block (F.entry_names i))
    (fun i => (fit i).trans_eq (congrArg (·.extra+1) (F.entry_names i)))

end
end P13.Completion
