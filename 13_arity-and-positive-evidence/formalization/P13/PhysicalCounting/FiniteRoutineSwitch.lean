import P13.PhysicalConditionalCall

/-! A finite tag can select a prepared routine whose controller has
a different size from the other branches. The finite sum of real
rules is compiled once. Only the selected branch runs. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack

def finiteRoutineSwitch : List AlignedRoutine→AlignedRoutine
  | [] => .skip
  | a::as => branchRoutine a (finiteRoutineSwitch as)

def finiteRoutinePC : (as : List AlignedRoutine) → (j : Fin as.length) →
    Fin (as.get j).control → Fin (finiteRoutineSwitch as).control
  | [], j => Fin.elim0 j
  | a::as, j => Fin.cases (motive:=fun k : Fin (as.length+1) =>
      Fin ((a::as).get k).control→Fin (finiteRoutineSwitch (a::as)).control)
        leftPC (fun k p => rightPC (finiteRoutinePC as k p)) j

private theorem map_branch_comp {p q r N : ℕ} (f : Fin q→Fin r) (g : Fin p→Fin q)
    (cfg : Config p N) :
    mapConfig f (mapConfig g cfg)=mapConfig (fun x => f (g x)) cfg := by
  rcases cfg with _|(_|⟨pc,i,j,t⟩) <;> rfl

theorem finite_switch_replay {N cap : ℕ} (as : List AlignedRoutine) (j : Fin as.length) (x : Fin N→Bool)
    {t u : Config (as.get j).control N} {ws : List (Fin 1)}
    (hTrace : BoundedTrace (as.get j).code x cap t ws)
    (hExit : FirstExit (as.get j).code x (as.get j).stop t ws u) :
    BoundedTrace (finiteRoutineSwitch as).code x cap (mapConfig (finiteRoutinePC as j) t) ws ∧
      FirstExit (finiteRoutineSwitch as).code x (finiteRoutineSwitch as).stop
        (mapConfig (finiteRoutinePC as j) t) ws (mapConfig (finiteRoutinePC as j) u) := by
  induction as with
  | nil => exact Fin.elim0 j
  | cons a as ih =>
    refine Fin.cases (motive:=fun j => ∀ {t u : Config ((a::as).get j).control N},
      BoundedTrace ((a::as).get j).code x cap t ws →
      FirstExit ((a::as).get j).code x ((a::as).get j).stop t ws u →
      BoundedTrace (finiteRoutineSwitch (a::as)).code x cap (mapConfig (finiteRoutinePC (a::as) j) t) ws ∧
        FirstExit (finiteRoutineSwitch (a::as)).code x (finiteRoutineSwitch (a::as)).stop
          (mapConfig (finiteRoutinePC (a::as) j) t) ws (mapConfig (finiteRoutinePC (a::as) j) u))
      ?_ ?_ j hTrace hExit
    · intro t u hTrace hExit
      exact branch_replay a (finiteRoutineSwitch as) true x hTrace hExit
    · intro k t u hTrace hExit
      obtain ⟨hT,hE⟩ := ih k hTrace hExit
      have h := branch_replay a (finiteRoutineSwitch as) false x hT hE
      simpa only [finiteRoutineSwitch,finiteRoutinePC,Fin.cases_succ,selectedPC,map_branch_comp] using h

def finiteRoutineEntry (as : List AlignedRoutine) (j : Fin as.length) :
    Fin (finiteRoutineSwitch as).control :=
  finiteRoutinePC as j (as.get j).code.initial

def taggedRoutineSwitch {q : ℕ} (A : Source q 1) (stop : Fin q→Bool)
    (as : List AlignedRoutine) (tag : Fin q→Fin as.length) : AlignedRoutine :=
  let B := finiteRoutineSwitch as
  ⟨q+B.control,link A B.code stop (fun p => finiteRoutineEntry as (tag p)),secondExit B.stop⟩

theorem tagged_routine_switch_first {q N cap : ℕ} (A : Source q 1) (stop : Fin q→Bool)
    (as : List AlignedRoutine) (tag : Fin q→Fin as.length) (x : Fin N→Bool)
    (i : Fin (N+2)) (j : ℕ) (t u v : ℕ→Symbol) (pc : Fin q) (ws : List (Fin 1)) (d : ℕ)
    (hA : FirstExit A x stop (alignedAt A.initial i j t) ws (alignedAt pc i j u))
    (hS : BoundedTrace A x cap (alignedAt A.initial i j t) ws)
    (hB : AlignedRun (as.get (tag pc)) x i j cap d u v) :
    AlignedRun (taggedRoutineSwitch A stop as tag) x i j cap (ws.length+1+d) t v := by
  let B := finiteRoutineSwitch as
  let resume := fun p => finiteRoutineEntry as (tag p)
  obtain ⟨pb,bs,hTime,hBS,hBE⟩ := hB.trace
  obtain ⟨hTS,hTE⟩ := finite_switch_replay as (tag pc) x hBS hBE
  have he : resumeConfig resume (alignedAt pc i j u)=
    mapConfig (finiteRoutinePC as (tag pc)) (alignedAt (as.get (tag pc)).code.initial i j u) := rfl
  obtain ⟨hAllB,_⟩ := hA.chain_bounded A B.code stop resume x (0 : Fin 1) hS (he.symm ▸ hTS)
  have hAll := linked_first_exit A B.code stop B.stop resume x (0 : Fin 1) hA (he.symm ▸ hTE)
  exact ⟨⟨rightPC (finiteRoutinePC as (tag pc) pb),ws++0::bs,by simp only [List.length_append,List.length_cons]; omega,
    hAllB,hAll⟩⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
