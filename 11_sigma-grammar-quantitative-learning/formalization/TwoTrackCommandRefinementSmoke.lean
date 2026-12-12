import P11.TwoTrackCommandRefinement

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.IndexedMachine
open CommandLoop

private def noop : Source 1 2 := ⟨0,fun _ _ _ _ => .reject⟩
private def D : Driver 2 1 1 2 where
  cmd _ := noop
  entry := 0
  returned _ _ := some 0
  branch p _ _ _ a := if p=0 then .next 1 .stay .stay else if a=1 then .accept else .reject

private def input : Fin 0 → Bool := Fin.elim0
private def s : Config 1 0 := initial noop
private def logical : Code (Fin 2) (Fin 2) Unit := fun p a =>
  if p=0 then some (.inl 1) else if a=1 then some (.inr ()) else none

private theorem exit_true (p : Fin 2) : atExit (D.exit p) s=true := rfl

private theorem resumes (p a : Fin 2) :
    resume D input p s a=(if p=0 then .regular 1 s else if a=1 then .accept else .reject) := by
  by_cases hp : p=0 <;> by_cases ha : a=1 <;> simp [resume,s,initial,noop,D,move,moveNat,hp,ha]

private theorem empty_call (p : Fin 2) (r : Result 2 1 0) (m : ℕ) :
    Call D input 0 p s r m ↔ ∃ a, resume D input p s a=r ∧ m=1 := by
  constructor
  · rintro ⟨t,w,a,h,_,he,hm⟩
    cases h with
    | done _ => exact ⟨a,he,hm.symm⟩
    | more hf _ => rw [exit_true] at hf; cases hf
  · rintro ⟨a,ha,rfl⟩
    exact ⟨s,[],a,.done (exit_true p),.nil (by decide),ha,rfl⟩

private def R : Refines D input 0 logical (fun _ => 1) where
  state x p t := x=p ∧ t=s
  noDirect := by
    rintro x p t w ⟨rfl,rfl⟩ h
    cases h with
    | cons hf _ => rw [exit_true] at hf; cases hf
  soundHalt := by
    rintro x p t m ⟨rfl,rfl⟩ h
    obtain ⟨a,ha,_⟩ := (empty_call x .accept m).mp h
    rw [resumes] at ha
    by_cases hp : x=0
    · simp [hp] at ha
    · by_cases hx : a=1
      · exact ⟨a,by simp [logical,hp,hx]⟩
      · simp [hp,hx] at ha
  soundStep := by
    rintro x p t q u m ⟨rfl,rfl⟩ h
    obtain ⟨a,ha,_⟩ := (empty_call x (.regular q u) m).mp h
    rw [resumes] at ha
    by_cases hp : x=0
    · simp [hp] at ha
      obtain ⟨rfl,rfl⟩ := ha
      exact ⟨a,1,by simp [logical,hp],rfl,rfl⟩
    · by_cases hx : a=1 <;> simp [hp,hx] at ha
  completeHalt := by
    rintro x p t a ⟨rfl,rfl⟩ h
    by_cases hp : x=0
    · simp [logical,hp] at h
    · have hx : a=1 := by by_contra hb; simp [logical,hp,hb] at h
      exact ⟨1,(empty_call x .accept 1).mpr ⟨a,by simp [resumes,hp,hx],rfl⟩,le_rfl⟩
  completeStep := by
    rintro x p t a y ⟨rfl,rfl⟩ h
    by_cases hp : x=0
    · simp [logical,hp] at h
      subst y
      exact ⟨1,s,1,(empty_call x (.regular 1 s) 1).mpr ⟨a,by simp [resumes,hp],rfl⟩,le_rfl,rfl,rfl⟩
    · by_cases hx : a=1 <;> simp [logical,hp,hx] at h

private theorem h : Charged logical (fun _ => 1) 0 2 :=
  .step (a:=0) rfl (.halt (a:=1) rfl)

example :
    ∃ w, w.length≤8 ∧
      Within (compile (program D)) input 1 (encode (mapConfig (pc (0 : Fin 2)) s)) w ∧
      P11.FixedTyping.LabelledGraph.read (unboundedStep (compile (program D)) input)
        (encode (mapConfig (pc (0 : Fin 2)) s)) w=none :=
  R.compiled_charged (show R.state 0 0 s from ⟨rfl,rfl⟩) h
