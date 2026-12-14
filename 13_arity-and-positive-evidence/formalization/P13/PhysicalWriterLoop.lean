import P13.PhysicalFooterWriter
import P13.PhysicalLoopExit

/-! A write-only call can loop through a genuine first exit. The
restart is silent and restores only the control, not the tape or
either head. Iteration keeps both the exact stream and space bound. -/
namespace P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter

def loopWriter {q c : ℕ} (W : SourceWriter q c) (again : Fin q→Bool) : SourceWriter q c where
  machine := looping W.machine again
  emit p i b a := if again p then none else W.emit p i b a

private theorem loop_output_before {q c n : ℕ} (W : SourceWriter q c) (again : Fin q→Bool)
    (x : Fin n→Bool) (p : Config q n) (a : Fin c) (h : atExit again p=false) :
    (loopWriter W again).outputAt x p a=W.outputAt x p a := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · rfl
  · rfl
  simp only [atExit] at h
  simp [loopWriter,SourceWriter.outputAt,h]

private theorem loop_output_silent {q c n : ℕ} (W : SourceWriter q c) (again : Fin q→Bool)
    (x : Fin n→Bool) (p : Config q n) (a : Fin c) (h : atExit again p=true) :
    (loopWriter W again).outputAt x p a=none := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · rfl
  · rfl
  simp only [atExit] at h
  simp [loopWriter,SourceWriter.outputAt,h]

theorem looping_writer_prefix {q c n : ℕ} (W : SourceWriter q c) (again stop : Fin q→Bool)
    (x : Fin n→Bool) {p u : Config q n} {as : List (Fin c)}
    (h : FirstExit W.machine x (fun p => again p || stop p) p as u) :
    let U := loopWriter W again
    read (TwoTrack.step U.machine x) p as=u ∧
    emission (TwoTrack.step U.machine x) (U.outputAt x) p as=
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | @more p a as u hNo _ ih =>
    have h' := (Bool.or_eq_false_iff.mp ((atExit_disj again stop p).symm.trans hNo)).1
    have he := looping_step_before W.machine again x p a h'
    have ho := loop_output_before W again x p a h'
    rcases ih with ⟨hR,hO⟩
    change read (TwoTrack.step (looping W.machine again) x) p (a::as)=u ∧ _
    refine ⟨by rw [read_cons,he]; exact hR,?_⟩
    simp only [emission,ho]
    change (W.outputAt x p a).toList ++ emission (TwoTrack.step (loopWriter W again).machine x)
      ((loopWriter W again).outputAt x) (TwoTrack.step (looping W.machine again) x p a) as=_
    rw [he,hO]

theorem WriterCall.loop_finish {q c n cap K : ℕ} {W : SourceWriter q c}
    {again stop : Fin q→Bool} {x : Fin n→Bool} {p u : Config q n} {o : List Bool}
    (h : WriterCall W x (fun p => again p || stop p) cap K p u o) (hu : atExit stop u=true) :
    WriterCall (loopWriter W again) x stop cap K p u o := by
  obtain ⟨as,hT,hE,hB,hO⟩ := h.witnessed
  obtain ⟨hE',hB'⟩ := looping_finish W.machine again stop x hE hB hu
  exact ⟨⟨as,hT,hE',hB',(looping_writer_prefix W again stop x hE).2.trans hO⟩⟩

theorem WriterCall.loop_more {q c n cap K J : ℕ} {W : SourceWriter q c}
    {again stop : Fin q→Bool} {x : Fin n→Bool} {p u v : Config q n} {o z : List Bool}
    (a : Fin c) (h : WriterCall W x (fun p => again p || stop p) cap K p u o)
    (hu : atExit again u=true) (hs : atExit stop u=false)
    (j : WriterCall (loopWriter W again) x stop cap J (restartAt W.machine u) v z) :
    WriterCall (loopWriter W again) x stop cap (K+J+1) p v (o++z) := by
  obtain ⟨as,hT,hE,hB,hO⟩ := h.witnessed
  obtain ⟨bs,jT,jE,jB,jO⟩ := j.witnessed
  obtain ⟨hA,hS⟩ := looping_iteration W.machine again stop x a hE hB hu hs jE jB
  obtain ⟨hRead,hEmit⟩ := looping_writer_prefix W again stop x hE
  refine ⟨⟨as++a::bs,by simp only [List.length_append,List.length_cons]; omega,hA,hS,?_⟩⟩
  rw [emission_append,hRead,hEmit,hO,emission,loop_output_silent W again x u a hu]
  change o++[].append (emission (TwoTrack.step (loopWriter W again).machine x)
    ((loopWriter W again).outputAt x) (TwoTrack.step (looping W.machine again) x u a) bs)=_
  rw [looping_restart_step W.machine again x u a hu,jO]
  rfl

end P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
