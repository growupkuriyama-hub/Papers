import P13.PhysicalCounting.FleischerJackSourceParsedValidator
import P13.PhysicalCounting.FleischerJackRawSourceSyntax

/-! With a missing source delimiter the physical pipeline cannot
reach the numeric continuation, including for arbitrary choice traces. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.CommandLoop

private def source_NoAcceptInstruction {q c : ℕ} (M : Source q c) : Prop :=
  ∀ p i s a, M.action p i s a≠.accept

private theorem source_link_no_accept_instr {q r c : ℕ} {A : Source q c} {B : Source r c}
    (exit : Fin q→Bool) (g : Fin q→Fin r) (ha : source_NoAcceptInstruction A) (hb : source_NoAcceptInstruction B) :
    source_NoAcceptInstruction (link A B exit g) := by
  intro p i s a
  have hMap {q r : ℕ} (f : Fin q→Fin r) (z : Op q) (h : z≠.accept) : mapOp f z≠.accept := by
    cases z <;> simp_all [mapOp]
  simp only [link]
  cases h : (finSumFinEquiv (m:=q) (n:=r)).symm p with
  | inl k =>
    by_cases hx : exit k=true
    · simp [h,hx]
    · simpa only [h,if_neg hx] using hMap leftPC _ (ha k i s a)
  | inr k => simpa only [h] using hMap rightPC _ (hb k i s a)

private theorem source_looping_no_accept_instr {q c : ℕ} (M : Source q c) (again : Fin q→Bool)
    (h : source_NoAcceptInstruction M) : source_NoAcceptInstruction (looping M again) := by
  intro p i t a
  simp only [looping]
  split
  · intro h'; cases h'
  · exact h p i t a

private theorem source_no_instr_no_accept {q c N : ℕ} (M : Source q c) (h : source_NoAcceptInstruction M) (x : Fin N→Bool)
    (p : Config q N) (hp : p≠none) (as : List (Fin c)) : read (TwoTrack.step M x) p as≠none := by
  have stepNo (p : Config q N) (hp : p≠none) (a : Fin c) : TwoTrack.step M x p a≠none := by
    rcases p with _|(_|⟨pc,i,j,t⟩)
    · exact (hp rfl).elim
    · intro h'; cases h'
    simp only [TwoTrack.step]
    cases he : M.action pc (readInput x i) (t j) a with
    | accept => exact (h pc _ _ a he).elim
    | reject => intro h'; cases h'
    | next k s di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj]
  induction as generalizing p with
  | nil => exact hp
  | cons a as ih =>
    rw [read_cons]
    exact ih _ (stepNo p hp a)

private theorem source_footer_field_no_accept (zero dst : Fin 128) : source_NoAcceptInstruction (footerField zero dst) := by
  unfold footerField footerFieldRound footerIncrement
  apply source_looping_no_accept_instr
  apply source_link_no_accept_instr
  · intro p i s a
    simp only [readLeftCell]
    split
    · intro h; cases h
    split
    · cases i <;> intro h <;> cases h
    · intro h; cases h
  · apply source_link_no_accept_instr
    · intro p i s a
      simp only [fixedAdvance]
      split <;> intro h <;> cases h
    · intro p i s a
      simp only [TwoTrack.Wide.program]
      split <;> intro h <;> cases h

private theorem source_three_fields_no_accept : source_NoAcceptInstruction threeFooterFields := by
  unfold threeFooterFields twoFooterFields
  exact source_link_no_accept_instr _ _ (source_link_no_accept_instr _ _ (source_footer_field_no_accept initZero initW)
      (source_footer_field_no_accept initZero initM)) (source_footer_field_no_accept initZero initN)

private theorem source_link_no_accept_from_left {q r c N : ℕ} (A : Source q c) (B : Source r c)
    (f : Fin q→Bool) (g : Fin q→Fin r) (x : Fin N→Bool) (p : Config q N)
    (ha : ∀ as, read (TwoTrack.step A x) p as≠none)
    (he : ∀ as u, ¬FirstExit A x f p as u) (as : List (Fin c)) :
    read (TwoTrack.step (link A B f g) x) (mapConfig leftPC p) as≠none := by
  intro h
  have hRun : Reach (unboundedStep (compile (link A B f g)) x) (encode (mapConfig leftPC p)) none := by
    rw [binary_reach_accept]
    exact ⟨as,h⟩
  rcases (link_accepts_cases A B f g x p).mp hRun with ⟨w,hW⟩|⟨u,w,_,_,hW,_⟩
  · exact ha w hW.replay
  · exact he w u hW

private theorem source_link_no_return_from_left {q r c N : ℕ} (A : Source q c) (B : Source r c)
    (f : Fin q→Bool) (f' : Fin r→Bool) (g : Fin q→Fin r) (x : Fin N→Bool) (p : Config q N)
    (he : ∀ as u, ¬FirstExit A x f p as u) (as : List (Fin c)) (v : Config (q+r) N) :
    ¬FirstExit (link A B f g) x (secondExit f') (mapConfig leftPC p) as v := by
  intro h
  obtain ⟨u,_,bs,_,_,_,_,hU,_⟩ := linked_first_exit_inv A B f f' g x h
  exact he bs u hU

private theorem source_choice_read_zero {q c N : ℕ} (M : Source q 1) (x : Fin N→Bool)
    (p : Config q N) (as : List (Fin c)) :
    read (TwoTrack.step (singleChoice M c) x) p as =
      read (TwoTrack.step M x) p (List.replicate as.length 0) := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih => simp only [List.length_cons,List.replicate_succ,read_cons,singleChoice_step,ih]

private theorem source_strip_fixed_choice_exit {q c N : ℕ} (M : Source q 1) (x : Fin N→Bool)
    (f : Fin q→Bool) {p u : Config q N} {as : List (Fin c)}
    (h : FirstExit (singleChoice M c) x f p as u) :
    FirstExit M x f p (List.replicate as.length 0) u := by
  induction h with
  | done he => exact .done he
  | more hp _ ih =>
    simp only [List.length_cons,List.replicate_succ]
    refine .more hp ?_
    simpa only [singleChoice_step] using ih


private theorem source_four_fields_no_accept : source_NoAcceptInstruction fourDfaFields := by
  unfold fourDfaFields
  exact source_link_no_accept_instr _ _ (source_footer_field_no_accept initZero initStartState)
    source_three_fields_no_accept

theorem blank_source_read_cannot_accept {N : ℕ} (x : Fin N→Bool) (as : List (Fin 1)) :
    read (TwoTrack.step blankDfaSource x) (initial blankDfaSource) as≠none := by
  let A := blankWorkspace 22 8
  let B := fourDfaFields
  let f := fun (_ : Fin (virtualControls A)) => B.initial
  obtain ⟨t,ws,ps,_,_,_,_,_,hE,_⟩ := blank_workspace_first x 22 8 (by decide)
  intro h
  have hRun : Reach (unboundedStep (compile blankDfaSource) x) (encode (initial blankDfaSource)) none := by
    rw [binary_reach_accept]
    exact ⟨as,h⟩
  have hCases := (link_accepts_cases A B (blankWorkspaceExit 22 8) f x (initial A)).mp hRun
  rcases hCases with ⟨w,hh⟩ | ⟨u,w,a,v,hReturn,hTail⟩
  · exact hE.before_not_accepted (fun p a b => by rw [Subsingleton.elim a b]) hh rfl
  · rw [hReturn.unique_end hE] at hTail
    exact source_no_instr_no_accept B source_four_fields_no_accept x _ (by intro he; cases he) _ hTail

set_option maxHeartbeats 1400000 in
theorem raw_source_validator_rejects_missing {r : ℕ} (K : Source r 2) {raw : List Bool}
    (hx : parseSourceFields raw=none) :
    ¬RawSourcePreparedAccepts (rawSourceValidatorThen K) raw := by
  let x := listInput raw
  let A := blankDfaSource
  let B := blankSourceShape
  let C := blankSourceLengthDecision
  let T := sourceNumericThen K
  have hA (as : List (Fin 1)) (u) : ¬FirstExit A x blankDfaSourceExit (initial A) as u :=
    fun he => by
      have hSome := (blank_source_returns_iff_parses raw).mp ⟨as,u,he⟩
      simp [hx] at hSome
  have ha (as : List (Fin 1)) : read (TwoTrack.step A x) (initial A) as≠none :=
    blank_source_read_cannot_accept x as
  have hB (as : List (Fin 1)) (u) : ¬FirstExit B x blankSourceShapeExit (initial B) as u :=
    source_link_no_return_from_left A sourceShapeBank.source blankDfaSourceExit sourceShapeBank.exit
      (fun _ => sourceShapeBank.source.initial) x (initial A) hA as u
  have hb (as : List (Fin 1)) : read (TwoTrack.step B x) (initial B) as≠none :=
    source_link_no_accept_from_left A sourceShapeBank.source blankDfaSourceExit
      (fun _ => sourceShapeBank.source.initial) x (initial A) ha hA as
  have hC (as : List (Fin 1)) (u) : ¬FirstExit C x blankSourceLengthExit (initial C) as u :=
    source_link_no_return_from_left B sourceLengthDecision.source blankSourceShapeExit sourceLengthDecision.exit
      (fun _ => sourceLengthDecision.source.initial) x (initial B) hB as u
  have hc (as : List (Fin 1)) : read (TwoTrack.step C x) (initial C) as≠none :=
    source_link_no_accept_from_left B sourceLengthDecision.source blankSourceShapeExit
      (fun _ => sourceLengthDecision.source.initial) x (initial B) hb hB as
  let D := singleChoice C 2
  have hD (as : List (Fin 2)) (u) : ¬FirstExit D x blankSourceLengthExit (initial D) as u := by
    intro he
    exact hC _ _ (source_strip_fixed_choice_exit C x blankSourceLengthExit he)
  have hd (as : List (Fin 2)) : read (TwoTrack.step D x) (initial D) as≠none := by
    change read (TwoTrack.step (singleChoice C 2) x) (initial C) as≠none
    rw [source_choice_read_zero]
    exact hc _
  intro h
  obtain ⟨as,_,hRun⟩ := h
  exact source_link_no_accept_from_left D (pad (Nat.le_succ _) T) blankSourceLengthExit
    (guardPC (fun p => !blankSourceLengthBad p) (fun _ => T.initial)) x (initial D) hd hD as hRun

end P13.Diagnostics.Indexed.PhysicalAdapter
