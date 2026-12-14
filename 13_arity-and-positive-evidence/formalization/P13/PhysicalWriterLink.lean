import P13.PhysicalWriteOnlyOutput
import P13.PhysicalFirstExitLink

/-! Linking two verified write-only calls preserves the two words
in order, and the switch itself is silent. -/
namespace P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter (secondExit linked_first_exit)

def linkWriter {q r c : ℕ} (W : SourceWriter q c) (V : SourceWriter r c)
    (f : Fin q→Bool) (resume : Fin q→Fin r) : SourceWriter (q+r) c where
  machine := link W.machine V.machine f resume
  emit p i b a :=
    match finSumFinEquiv.symm p with
    | .inl x => if f x then none else W.emit x i b a
    | .inr y => V.emit y i b a

private theorem left_output {q r c n : ℕ} (W : SourceWriter q c) (V : SourceWriter r c)
    (f : Fin q→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool) (p : Config q n) (a : Fin c)
    (hp : atExit f p=false) :
    (linkWriter W V f resume).outputAt x (mapConfig leftPC p) a=W.outputAt x p a := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · rfl
  · rfl
  change f s=false at hp
  simp [linkWriter,SourceWriter.outputAt,mapConfig,leftPC,hp]

private theorem right_output {q r c n : ℕ} (W : SourceWriter q c) (V : SourceWriter r c)
    (f : Fin q→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool) (p : Config r n) (a : Fin c) :
    (linkWriter W V f resume).outputAt x (mapConfig rightPC p) a=V.outputAt x p a := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · rfl
  · rfl
  simp [linkWriter,SourceWriter.outputAt,mapConfig,rightPC]

private theorem switch_silent {q r c n : ℕ} (W : SourceWriter q c) (V : SourceWriter r c)
    (f : Fin q→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool) (p : Config q n) (a : Fin c)
    (hp : atExit f p=true) :
    (linkWriter W V f resume).outputAt x (mapConfig leftPC p) a=none := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · rfl
  · rfl
  change f s=true at hp
  simp [linkWriter,SourceWriter.outputAt,mapConfig,leftPC,hp]

theorem right_emission {q r c n : ℕ} (W : SourceWriter q c) (V : SourceWriter r c)
    (f : Fin q→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool) (p : Config r n)
    (bs : List (Fin c)) :
    let U := linkWriter W V f resume
    emission (TwoTrack.step U.machine x) (U.outputAt x) (mapConfig rightPC p) bs=
      emission (TwoTrack.step V.machine x) (V.outputAt x) p bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons a bs ih =>
    simp only [emission,right_output]
    change (V.outputAt x p a).toList++
      emission (TwoTrack.step (link W.machine V.machine f resume) x) ((linkWriter W V f resume).outputAt x)
        (TwoTrack.step (link W.machine V.machine f resume) x (mapConfig rightPC p) a) bs=_
    rw [link_second_step]
    exact congrArg ((V.outputAt x p a).toList ++ ·) (ih (TwoTrack.step V.machine x p a))

theorem linked_emission {q r c n : ℕ} (W : SourceWriter q c) (V : SourceWriter r c)
    (f : Fin q→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p s : Config q n} {as : List (Fin c)} (h : FirstExit W.machine x f p as s)
    (a : Fin c) (bs : List (Fin c)) :
    let U := linkWriter W V f resume
    emission (TwoTrack.step U.machine x) (U.outputAt x) (mapConfig leftPC p) (as++a::bs)=
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as++
      emission (TwoTrack.step V.machine x) (V.outputAt x) (resumeConfig resume s) bs := by
  let U := linkWriter W V f resume
  induction h with
  | @done p hp =>
    simp only [List.nil_append,emission,switch_silent W V f resume x p a hp,Option.toList_none]
    change emission (TwoTrack.step U.machine x) (U.outputAt x)
      (TwoTrack.step (link W.machine V.machine f resume) x (mapConfig leftPC p) a) bs=_
    rw [link_switch W.machine V.machine f resume x p a hp,right_emission]
  | @more p d ds s hp _ ih =>
    dsimp only
    rw [List.cons_append,emission,left_output W V f resume x p d hp]
    change (W.outputAt x p d).toList ++
      emission (TwoTrack.step U.machine x) (U.outputAt x)
        (TwoTrack.step (link W.machine V.machine f resume) x (mapConfig leftPC p) d) (ds++a::bs)=_
    rw [link_first_step W.machine V.machine f resume x p d hp]
    apply Eq.trans (congrArg ((W.outputAt x p d).toList ++ ·) ih)
    simp only [emission,List.append_assoc]

theorem linked_writer_first {q r c n : ℕ} (W : SourceWriter q c) (V : SourceWriter r c)
    (f : Fin q→Bool) (g : Fin r→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p s : Config q n} {t : Config r n} {as bs : List (Fin c)} (a : Fin c)
    (h : FirstExit W.machine x f p as s)
    (j : FirstExit V.machine x g (resumeConfig resume s) bs t) :
    let U := linkWriter W V f resume
    FirstExit U.machine x (secondExit g) (mapConfig leftPC p) (as++a::bs) (mapConfig rightPC t) ∧
    emission (TwoTrack.step U.machine x) (U.outputAt x) (mapConfig leftPC p) (as++a::bs)=
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as++
      emission (TwoTrack.step V.machine x) (V.outputAt x) (resumeConfig resume s) bs :=
  ⟨linked_first_exit W.machine V.machine f g resume x a h j,linked_emission W V f resume x h a bs⟩

theorem linked_writer_bounded_binary {q r c n cap : ℕ} (W : SourceWriter q c) (V : SourceWriter r c)
    (f : Fin q→Bool) (g : Fin r→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p s : Config q n} {t : Config r n} {as bs : List (Fin c)} (a : Fin c)
    (h : FirstExit W.machine x f p as s)
    (j : FirstExit V.machine x g (resumeConfig resume s) bs t)
    (hB : BoundedTrace W.machine x cap p as)
    (jB : BoundedTrace V.machine x cap (resumeConfig resume s) bs) :
    let U := linkWriter W V f resume
    let M := compileWriter U
    let p' := encode (mapConfig (leftPC (r:=r)) p)
    let cs := TwoTrack.expand (as++a::bs)
    Within M.machine x (2*cap+1) p' cs ∧
    read (unboundedStep M.machine x) p' cs=encode (mapConfig (rightPC (q:=q)) t) ∧
    emission (unboundedStep M.machine x) (M.outputAt x) p' cs=
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as++
      emission (TwoTrack.step V.machine x) (V.outputAt x) (resumeConfig resume s) bs := by
  let U := linkWriter W V f resume
  have hFirst := h.before.link_trace W.machine V.machine f resume x hB
  have hSecond := (link_second_trace_iff W.machine V.machine f resume x _ _).mpr jB
  have hCap : head (mapConfig (leftPC (r:=r)) s)≤cap := by
    simpa only [head_mapConfig,resumeConfig] using jB.initial_head_le
  have hBoth : BoundedTrace U.machine x cap (mapConfig leftPC p) (as++a::bs) := by
    apply hFirst.append
    rw [link_first_replay W.machine V.machine f resume x h]
    apply BoundedTrace.cons hCap
    rw [link_switch W.machine V.machine f resume x s a h.at_end]
    exact hSecond
  obtain ⟨hExit,hO⟩ := linked_writer_first W V f g resume x a h j
  exact replay_writer_first_exit U x (secondExit g) hExit hBoth hO

end P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
