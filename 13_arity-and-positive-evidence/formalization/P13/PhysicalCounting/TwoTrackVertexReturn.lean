import P13.PhysicalCounting.TwoTrackVertexGuess
import P13.PhysicalCounting.TwoTrackSequenceInverse

/-! Bounded nondeterministic selection as a re-entrant command, not
only as a closed acceptance harness. Both range outcomes have distinct
return labels; a surrounding controller rejects the false label. -/
namespace P11.Complexity.WorkTape.TwoTrack.Guess

open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

abbrev rangeSize (C : ℕ) := 4*Wide.size C
abbrev selectSize (C : ℕ) := (C+2)+(2+rangeSize C)

def enterRows : Source 2 2 where
  initial := 0
  action p _ x _ := if p=0 then .next 1 x .stay .right else .next 1 x .stay .stay

def enterExit (p : Fin 2) : Bool := p.val==1

def rangeProgram {C : ℕ} (sz dst tmp : Fin C) : Source (rangeSize C) 2 :=
  singleChoice (Wide.drive (Wide.vertexDriver sz dst tmp)) 2

def enteredRange {C : ℕ} (sz dst tmp : Fin C) : Source (2+rangeSize C) 2 :=
  link enterRows (rangeProgram sz dst tmp) enterExit (fun _ => (rangeProgram sz dst tmp).initial)

def selectProgram {C : ℕ} (sz dst tmp : Fin C) : Source (selectSize C) 2 :=
  link (program dst) (enteredRange sz dst tmp) (exit (C:=C))
    (fun _ => (enteredRange sz dst tmp).initial)

def selectExit {C : ℕ} : Fin (selectSize C) → Bool :=
  finalExit (finalExit (Wide.nodeExit Wide.vertexStop))

def selectFlag {C : ℕ} (p : Fin (selectSize C)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => false
  | .inr q =>
    match finSumFinEquiv.symm q with
    | .inl _ => false
    | .inr u => Wide.vertexFlag (C:=C) u

def selectStart {C n : ℕ} (dst : Fin C) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (selectSize C) n :=
  mapConfig leftPC (active (ready dst) i (b+1) t)

def selectReturn {C n : ℕ} (sz dst tmp : Fin C) (ok : Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) : Config (selectSize C) n :=
  mapConfig rightPC (mapConfig rightPC
    (Wide.driveStart (Wide.vertexDriver sz dst tmp) (Wide.vertexResult ok) i (b+1) t))

private theorem enter_step {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    step enterRows input (some (some ((0 : Fin 2),i,b,t))) a=
      some (some ((1 : Fin 2),i,b+1,t)) := by simp [step,enterRows,move,moveNat,Counter.put_same]

private theorem enters {n k : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (hk : b+1≤k) :
    FirstExit enterRows input enterExit (some (some ((0 : Fin 2),i,b,t))) [0]
      (some (some ((1 : Fin 2),i,b+1,t))) ∧
    BoundedTrace enterRows input k (some (some ((0 : Fin 2),i,b,t))) [0] := by
  refine ⟨.more rfl ?_,.cons (show b≤k from by omega) ?_⟩
  · rw [enter_step]; exact .done rfl
  · rw [enter_step]; exact .nil hk

theorem flag_at_return {C n : ℕ} (sz dst tmp : Fin C) (ok : Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) :
    atExit (selectFlag (C:=C)) (selectReturn sz dst tmp ok i b t)=ok := by
  cases ok <;> simp [selectReturn,atExit,selectFlag,Wide.driveStart,mapConfig,Wide.active,
    rightPC,Wide.vertexResult,Wide.vertexFlag,Wide.drivePC]

/-- The upper bound on the operation count is linear in bank width
and independent of the value and the output flag. -/
theorem select_first_exit_for_stream {C n : ℕ} (sz dst tmp : Fin C) (hne : sz≠tmp)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) (a : ℕ → Fin 2) :
    let vs := fill dst a 0 ws
    let ok := decide (value (column dst vs)<value (column sz vs))
    ∃ u w, w.length≤10*(C*ws.length)+11 ∧
      FirstExit (selectProgram sz dst tmp) input (selectExit (C:=C))
        (selectStart dst i b t) w (selectReturn sz dst tmp ok i b u) ∧
      BoundedTrace (selectProgram sz dst tmp) input (b+1+C*ws.length) (selectStart dst i b t) w ∧
      Rows u (b+1) (Wide.vertexRows sz dst tmp vs) ∧ (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  let vs := fill dst a 0 ws
  let D := Wide.vertexDriver sz dst tmp
  let O := rangeProgram sz dst tmp
  let R := enteredRange sz dst tmp
  let k := b+1+C*ws.length
  obtain ⟨v,hguess,hs,hrows,hout⟩ := first_exit_for_stream dst input i b t ws hl hw hm a
  have hl' := (hout b (.inl le_rfl)).trans hl
  have hm' : v (b+1+C*vs.length)=marker := by rw [show vs.length=ws.length from fill_length ..,hout _ (.inr (by omega)),hm]
  obtain ⟨ys,u,hfuel,hsp,hverify,hu,ho⟩ := Wide.vertex_range_first_exit sz dst tmp hne
    input i b v vs hl' hrows hm'
  obtain ⟨hv,hv'⟩ := hverify.singleChoice hsp (0 : Fin 2)
  obtain ⟨he,he'⟩ := enters input i b v (k:=k) (by dsimp [k]; omega)
  have hpos : resumeConfig (fun (_ : Fin 2) => O.initial)
      (some (some ((1 : Fin 2),i,b+1,v)))=Wide.driveStart D 0 i (b+1) v := rfl
  rw [←hpos] at hv hv'
  have hv'' : BoundedTrace O input k (resumeConfig (fun (_ : Fin 2) => O.initial)
      (some (some ((1 : Fin 2),i,b+1,v)))) (List.replicate ys.length 0) := by
    simpa only [k,vs,fill_length] using hv'
  obtain ⟨hr,hsp'⟩ := he.sequential enterRows O enterExit (Wide.nodeExit Wide.vertexStop)
    (fun _ => O.initial) input 0 hv he' hv''
  have hstart : resumeConfig (fun (_ : Fin (C+2)) => R.initial) (active done i b v)=
      mapConfig leftPC (some (some ((0 : Fin 2),i,b,v))) := rfl
  rw [←hstart] at hr hsp'
  obtain ⟨hf,hb⟩ := hguess.sequential (program dst) R (exit (C:=C)) (finalExit (Wide.nodeExit Wide.vertexStop))
    (fun _ => R.initial) input 0 hr hs hsp'
  refine ⟨u,_,?_,hf,hb,hu,?_⟩
  · rw [List.length_append,List.length_cons,script_length,List.length_append,List.length_cons,
      List.length_cons,List.length_nil,List.length_replicate]
    rw [show vs.length=ws.length from fill_length ..] at hfuel
    omega
  · rw [show vs.length=ws.length from fill_length ..] at ho
    intro p hp
    exact (ho p hp).trans (hout p hp)

/-- Arbitrary finite first-exit traces yield the same range verdict
as their stored candidate. No selected replay is assumed here. -/
theorem select_exact_return {C n k : ℕ} (sz dst tmp : Fin C) (hne : sz≠tmp)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    {w : List (Fin 2)} {v : Config (selectSize C) n}
    (h : FirstExit (selectProgram sz dst tmp) input (selectExit (C:=C)) (selectStart dst i b t) w v)
    (hs : BoundedTrace (selectProgram sz dst tmp) input k (selectStart dst i b t) w) :
    ∃ a u, let vs := fill dst a 0 ws
      v=selectReturn sz dst tmp (decide (value (column dst vs)<value (column sz vs))) i b u ∧
      Rows u (b+1) (Wide.vertexRows sz dst tmp vs) ∧ (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  let O := rangeProgram sz dst tmp
  let R := enteredRange sz dst tmp
  let T := Wide.vertexDriver sz dst tmp
  obtain ⟨x,y,w₀,d,w₁,_,rfl,hg,_,hr,hsr⟩ := h.sequential_inverse (program dst) R
    (exit (C:=C)) (finalExit (Wide.nodeExit Wide.vertexStop)) (fun _ => R.initial) input _ _ _ hs
  obtain ⟨t',_,rfl,hxs,_,hxframe⟩ := exact_first_exit dst input i b t ws hl hw hm hg
  let a := fun (j : ℕ) => w₀[j]?.getD 0
  let vs := fill dst a 0 ws
  have ht' : t' b=marker := (hxframe b (.inl le_rfl)).trans hl
  have hm' : t' (b+1+C*vs.length)=marker := by rw [show vs.length=ws.length from fill_length ..,hxframe _ (.inr (by omega)),hm]
  change FirstExit R input (finalExit (Wide.nodeExit Wide.vertexStop))
    (mapConfig leftPC (some (some ((0 : Fin 2),i,b,t')))) w₁ y at hr
  obtain ⟨e,z,xs,a₁,ys,_,rfl,he,_,hz,_⟩ := hr.sequential_inverse enterRows O enterExit
    (Wide.nodeExit Wide.vertexStop) (fun _ => O.initial) input _ _ _ hsr
  obtain ⟨he',_⟩ := enters input i b t' (k:=b+1) le_rfl
  have hsame := he.same_result (fun p a d => by
    rcases p with _ | (_ | ⟨p,i,j,t⟩) <;> rfl) he'
  subst e
  obtain ⟨zs,u,_,hsp,hv,hu,hout⟩ := Wide.vertex_range_first_exit sz dst tmp hne
    input i b t' vs ht' hxs hm'
  obtain ⟨hv',_⟩ := hv.singleChoice hsp (0 : Fin 2)
  have hpos : resumeConfig (fun (_ : Fin 2) => O.initial)
      (some (some ((1 : Fin 2),i,b+1,t')))=Wide.driveStart T 0 i (b+1) t' := rfl
  rw [hpos] at hz
  have hb (p : Config (rangeSize C) n) (a d : Fin 2) : step O input p a=step O input p d := by
    simp [O,rangeProgram]
  have hreturn := hz.same_result hb hv'
  subst z
  rw [show vs.length=ws.length from fill_length ..] at hout
  exact ⟨a,u,rfl,hu,fun p hp => (hout p hp).trans (hxframe p hp)⟩


theorem accepted_return_is_vertex {C n k : ℕ} (sz dst tmp : Fin C) (hst : sz≠tmp) (hsd : sz≠dst)
    (hdt : dst≠tmp) (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    {w : List (Fin 2)} {v : Config (selectSize C) n}
    (h : FirstExit (selectProgram sz dst tmp) input (selectExit (C:=C)) (selectStart dst i b t) w v)
    (hs : BoundedTrace (selectProgram sz dst tmp) input k (selectStart dst i b t) w)
    (hok : atExit (selectFlag (C:=C)) v=true) :
    ∃ (j : Fin (value (column sz ws))) (u : ℕ → Symbol),
      let vs := Wide.vertexRows sz dst tmp (fill dst (chooseValue dst j.val) 0 ws)
      v=selectReturn sz dst tmp true i b u ∧ Rows u (b+1) vs ∧ value (column dst vs)=j.val ∧
      (∀ col, col≠dst → col≠tmp → column col vs=column col ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨a,u,rfl,hu,ho⟩ := select_exact_return sz dst tmp hst input i b t ws hl hw hm h hs
  rw [flag_at_return] at hok
  have hk := of_decide_eq_true hok
  rw [preserves_column dst sz hsd] at hk
  let j : Fin (value (column sz ws)) := ⟨_,hk⟩
  rw [canonical_guess dst a ws] at hu
  have hcap : value (column sz ws)<2^ws.length := by simpa [column] using Counter.value_lt (column sz ws)
  refine ⟨j,u,?_,hu,?_,?_,ho⟩
  · rw [hok]
  · rw [Wide.vertexRows_other _ _ _ _ hdt,filled_value _ _ _ (j.isLt.trans hcap)]
  · intro col hc ht
    rw [Wide.vertexRows_other _ _ _ _ ht,preserves_column _ _ hc]

theorem select_any_vertex {C n : ℕ} (sz dst tmp : Fin C) (hst : sz≠tmp) (hsd : sz≠dst)
    (hdt : dst≠tmp) (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    (j : Fin (value (column sz ws))) :
    ∃ u w, let vs := Wide.vertexRows sz dst tmp (fill dst (chooseValue dst j.val) 0 ws)
      w.length≤10*(C*ws.length)+11 ∧ FirstExit (selectProgram sz dst tmp) input (selectExit (C:=C))
        (selectStart dst i b t) w (selectReturn sz dst tmp true i b u) ∧
      BoundedTrace (selectProgram sz dst tmp) input (b+1+C*ws.length) (selectStart dst i b t) w ∧
      Rows u (b+1) vs ∧ value (column dst vs)=j.val ∧
      (∀ col, col≠dst → col≠tmp → column col vs=column col ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨u,w,hf,he,hs,hu,ho⟩ := select_first_exit_for_stream sz dst tmp hst input i b t ws hl hw hm
    (chooseValue dst j.val)
  have hcap : value (column sz ws)<2^ws.length := by simpa [column] using Counter.value_lt (column sz ws)
  have hv := filled_value dst ws j.val (j.isLt.trans hcap)
  rw [preserves_column dst sz hsd,hv,decide_eq_true j.isLt] at he
  refine ⟨u,w,hf,he,hs,hu,?_,?_,ho⟩
  · rw [Wide.vertexRows_other _ _ _ _ hdt,hv]
  · intro col hc ht
    rw [Wide.vertexRows_other _ _ _ _ ht,preserves_column _ _ hc]


private def NoAccept {q c : ℕ} (M : Source q c) : Prop := ∀ p i t a, M.action p i t a≠.accept

private theorem no_accept_map {q r : ℕ} (f : Fin q → Fin r) (op : Op q) (h : op≠.accept) :
    mapOp f op≠.accept := by cases op <;> simp [mapOp] at h ⊢

private theorem no_accept_link {q r c : ℕ} {M : Source q c} {N : Source r c}
    (hM : NoAccept M) (hN : NoAccept N) (e : Fin q → Bool) (f : Fin q → Fin r) :
    NoAccept (link M N e f) := by
  intro p i t a
  simp only [link]
  split
  · rename_i u hu
    by_cases he : e u=true
    · simp [he]
    · simpa only [if_neg he] using no_accept_map leftPC _ (hM u i t a)
  · exact no_accept_map rightPC _ (hN _ i t a)

private theorem guess_no_accept {C : ℕ} (dst : Fin C) : NoAccept (program dst) := by
  intro p i t a
  simp only [program]
  split <;> simp

private theorem enter_no_accept : NoAccept enterRows := by
  intro p i t a
  simp only [enterRows]
  split <;> simp

private theorem range_no_accept {C : ℕ} (sz dst tmp : Fin C) : NoAccept (rangeProgram sz dst tmp) := by
  intro p i t a
  let ps := (finProdFinEquiv (m:=4) (n:=Wide.size C)).symm p
  change Wide.driveAction (Wide.vertexDriver sz dst tmp) ps.1 ps.2 i t 0≠.accept
  cases h : Wide.doneFlag (C:=C) ps.2 with
  | none =>
    simp only [Wide.driveAction,h]
    apply no_accept_map
    simp only [Wide.Command.macro,Wide.program]
    split <;> simp
  | some f => simp [Wide.driveAction,h,Wide.vertexDriver]

private theorem select_no_accept {C : ℕ} (sz dst tmp : Fin C) : NoAccept (selectProgram sz dst tmp) :=
  no_accept_link (guess_no_accept dst)
    (no_accept_link enter_no_accept (range_no_accept sz dst tmp) enterExit (fun _ => (rangeProgram sz dst tmp).initial))
    (exit (C:=C)) (fun _ => (enteredRange sz dst tmp).initial)

theorem select_never_accepts {C n : ℕ} (sz dst tmp : Fin C) (input : Fin n → Bool)
    (s : Config (selectSize C) n) (hs : s≠none) (w : List (Fin 2)) :
    P11.FixedTyping.LabelledGraph.read (step (selectProgram sz dst tmp) input) s w≠none := by
  have nh {p : Config (selectSize C) n} (hp : p≠none) (a : Fin 2) : step (selectProgram sz dst tmp) input p a≠none := by
    rcases p with _ | (_ | ⟨p,i,j,t⟩)
    · contradiction
    · simp [step]
    have he := select_no_accept sz dst tmp p (readInput input i) (t j) a
    simp only [step]
    cases ha : (selectProgram sz dst tmp).action p (readInput input i) (t j) a with
    | accept => exact (he ha).elim
    | reject => simp
    | next u b di dj =>
      cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj]
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (nh hs a)

end P11.Complexity.WorkTape.TwoTrack.Guess
