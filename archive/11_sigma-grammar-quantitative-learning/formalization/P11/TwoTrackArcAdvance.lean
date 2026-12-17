import P11.TwoTrackOutgoingReturnExact
import P11.TwoTrackSequenceInverse

/-! Continue a verified real arc by making the selected destination
the next current vertex. Copying uses the existing physical ALU;
it does not widen or rebuild the work bank. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

abbrev commitSize := 2+Wide.size C
abbrev advanceSize := (3*Q+1)+commitSize

def writeCurrent : Source (Wide.size C) 2 := Wide.program .copy candidate rowSlot false

def commit : Source commitSize 2 :=
  link Guess.enterRows writeCurrent Guess.enterExit (fun _ => writeCurrent.initial)

def advance : Source advanceSize 2 :=
  link edgeReturnBlock.source commit edgeReturnBlock.exit (fun _ => commit.initial)

def advanceExit : Fin advanceSize → Bool := finalExit (finalExit (Wide.exit (C:=C)))

def advanceStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config advanceSize n :=
  mapConfig leftPC (mapConfig leftPC (mapConfig (CommandLoop.pc (0 : Fin 3)) (entry 0 i (b+1) t)))

def commitStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config commitSize n :=
  mapConfig leftPC (some (some ((0 : Fin 2),i,b,t)))

def commitReturn {n : ℕ} (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config commitSize n :=
  mapConfig rightPC (Wide.active (Wide.done (C:=C) f) i b t)

def afterCommit (ws : List (Row C)) : Bool × List (Row C) :=
  Wide.evaluate .copy candidate rowSlot false ws

@[simp] theorem commit_width (ws : List (Row C)) : (afterCommit ws).2.length=ws.length := by
  simp [afterCommit]

@[simp] theorem commit_current (ws : List (Row C)) :
    column rowSlot (afterCommit ws).2=column candidate ws := Wide.copy_destination _ _ _ _

theorem commit_retains (c : Fin C) (h : c≠rowSlot) (ws : List (Row C)) :
    column c (afterCommit ws).2=column c ws := Wide.other_column _ _ _ _ _ _ h

private theorem advance_head_step {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (a : Fin 2) :
    step Guess.enterRows inp (some (some ((0 : Fin 2),i,b,t))) a=
      some (some ((1 : Fin 2),i,b+1,t)) := by
  simp [step,Guess.enterRows,move,moveNat,Counter.put_same]

private theorem advance_head_exit {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (hk : b+1≤k) :
    FirstExit Guess.enterRows inp Guess.enterExit (some (some ((0 : Fin 2),i,b,t))) [0]
      (some (some ((1 : Fin 2),i,b+1,t))) ∧
    BoundedTrace Guess.enterRows inp k (some (some ((0 : Fin 2),i,b,t))) [0] := by
  refine ⟨.more rfl ?_,.cons (show b≤k from by omega) ?_⟩
  · rw [advance_head_step]; exact .done rfl
  · rw [advance_head_step]; exact .nil hk

theorem commit_replay {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) :
    ∃ u w, w.length≤4*(C*ws.length)+4 ∧ FirstExit commit inp (finalExit (Wide.exit (C:=C)))
        (commitStart i b t) w (commitReturn (afterCommit ws).1 i b u) ∧
      BoundedTrace commit inp (b+1+C*ws.length) (commitStart i b t) w ∧
      Rows u (b+1) (afterCommit ws).2 ∧ (∀ c, c≤b ∨ b+C*ws.length<c → u c=t c) := by
  obtain ⟨w,u,ha,hc,hs,hu,hf⟩ := Wide.bank_first_exit .copy candidate rowSlot false (0 : Fin 2)
    inp i b t ws hl hw hm
  obtain ⟨he,hse⟩ := advance_head_exit inp i b t (k:=b+1+C*ws.length) (by omega)
  exact ⟨u,[0]++0::w,by simp; omega,
    (he.sequential Guess.enterRows writeCurrent Guess.enterExit (Wide.exit (C:=C))
      (fun _ => writeCurrent.initial) inp 0 hc hse hs).1,
    (he.sequential Guess.enterRows writeCurrent Guess.enterExit (Wide.exit (C:=C))
      (fun _ => writeCurrent.initial) inp 0 hc hse hs).2,hu,hf⟩

theorem commit_exact {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    {w : List (Fin 2)} {v : Config commitSize n}
    (he : FirstExit commit inp (finalExit (Wide.exit (C:=C))) (commitStart i b t) w v) :
    ∃ u, v=commitReturn (afterCommit ws).1 i b u ∧ Rows u (b+1) (afterCommit ws).2 ∧
      (∀ c, c≤b ∨ b+C*ws.length<c → u c=t c) := by
  obtain ⟨u,w',_,he',_,hu,hf⟩ := commit_replay inp i b t ws hl hw hm
  have hblind (p : Config commitSize n) (a d : Fin 2) : step commit inp p a=step commit inp p d := by
    rcases p with _ | (_ | ⟨p,i,j,t⟩)
    · rfl
    · rfl
    simp only [step,commit,link]
    cases h : finSumFinEquiv.symm p <;> rfl
  exact ⟨u,he.same_result hblind he',hu,hf⟩

private theorem output_frame {b : ℕ} {t u v : ℕ → Symbol} {ws ws' : List (Row C)}
    (hlen : ws'.length=ws.length)
    (hu : ∀ p, p≤b ∨ b+C*ws.length<p → u p=t p)
    (hv : ∀ p, p≤b ∨ b+C*ws'.length<p → v p=u p) :
    ∀ p, p≤b ∨ b+C*ws.length<p → v p=t p := by
  intro p hp
  exact (hv p (by rwa [hlen])).trans (hu p hp)

def advanceCost (n W : ℕ) : ℕ := arcBoundaryCost n W+4*(C*W)+6

/-- Complete live-state handoff for a genuine requested edge. The
next call can start one cell right from this return, with its current
register already set. -/
theorem advance_from_arc_costed {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hedge : A row col=true) :
    let inp := Wide.graphInput A s t
    ∃ u ws' w f, w.length≤ advanceCost (Wide.graphSize s t) ws.length ∧ FirstExit advance inp advanceExit (advanceStart i b tape) w
        (mapConfig rightPC (commitReturn f (Wide.graphDataAt s t row col) b u)) ∧
      BoundedTrace advance inp (b+1+C*ws.length) (advanceStart i b tape) w ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ value (column rowSlot ws')=col.val ∧
      (∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=tape p) := by
  let inp := Wide.graphInput A s t
  obtain ⟨v,vs,w,hwcost,hv,hlen,hc,hs,houtside,he,hsp⟩ := returns_chosen_neighbour_costed A s t row col i b tape ws
    hz hr hd hcap hl hw hm hedge
  have hl' := (houtside b (.inl le_rfl)).trans hl
  have hm' : v (b+1+C*vs.length)=marker := by rw [hlen,houtside _ (.inr (by omega)),hm]
  obtain ⟨u,z,hzcost,hnext,hspace,hu,hf⟩ := commit_replay inp (Wide.graphDataAt s t row col) b v vs hl' hv hm'
  rw [hlen] at hspace
  obtain ⟨he',hsp'⟩ := he.sequential edgeReturnBlock.source commit edgeReturnBlock.exit
    (finalExit (Wide.exit (C:=C))) (fun _ => commit.initial) inp 0 hnext hsp hspace
  rw [hlen] at hzcost
  refine ⟨u,_,w++0::z,_,?_,he',hsp',hu,(commit_width vs).trans hlen,by rw [commit_current,hc],?_,
    output_frame hlen houtside hf⟩
  · simp only [List.length_append,List.length_cons,advanceCost]
    omega
  · intro c h₁ h₂ h₃ h₄
    exact (commit_retains c h₃ vs).trans (hs c h₁ h₂ h₃ h₄)

theorem advance_from_arc {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hedge : A row col=true) :
    let inp := Wide.graphInput A s t
    ∃ u ws' w f, FirstExit advance inp advanceExit (advanceStart i b tape) w
        (mapConfig rightPC (commitReturn f (Wide.graphDataAt s t row col) b u)) ∧
      BoundedTrace advance inp (b+1+C*ws.length) (advanceStart i b tape) w ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ value (column rowSlot ws')=col.val ∧
      (∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=tape p) := by
  obtain ⟨u,vs,w,f,_,he,ht,hu,hlen,hnum,hc,hframe⟩ :=
    advance_from_arc_costed A s t row col i b tape ws hz hr hd hcap hl hw hm hedge
  exact ⟨u,vs,w,f,he,ht,hu,hlen,hnum,hc,hframe⟩

/-- Any successful advance corresponds to an actual edge and returns
a correctly initialized current register for the next iteration. -/
theorem advance_exact_within {N k : ℕ} (A : Fin N → Fin N → Bool) (s t row : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤k)
    {w : List (Fin 2)} {v : Config advanceSize (Wide.graphSize s t)}
    (he : FirstExit advance (Wide.graphInput A s t) advanceExit (advanceStart i b tape) w v)
    (hs : BoundedTrace advance (Wide.graphInput A s t) k (advanceStart i b tape) w) :
    ∃ (col : Fin N) (u : ℕ → Symbol) (ws' : List (Row C)) (f : Bool),
      A row col=true ∧ v=mapConfig rightPC (commitReturn f (Wide.graphDataAt s t row col) b u) ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ value (column rowSlot ws')=col.val ∧
      (∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=tape p) := by
  let inp := Wide.graphInput A s t
  obtain ⟨r,z,_,_,_,_,rfl,hf,hsp,hnext,_⟩ := he.sequential_inverse edgeReturnBlock.source commit edgeReturnBlock.exit
    (finalExit (Wide.exit (C:=C))) (fun _ => commit.initial) inp _ _ _ hs
  obtain ⟨col,t',ws',hcol,hrows,hlen,hnum,hcols,hframe,hr'⟩ :=
    every_arc_return_is_neighbour_within A s t row i b tape ws hz hr hd hcap hl hw hm hk hf hsp
  rw [hr'] at hnext
  have hl' := (hframe b (.inl le_rfl)).trans hl
  have hm' : t' (b+1+C*ws'.length)=marker := by rw [hlen,hframe _ (.inr (by omega)),hm]
  obtain ⟨u,rfl,hu,hf⟩ := commit_exact inp (Wide.graphDataAt s t row col) b t' ws' hl' hrows hm' hnext
  refine ⟨col,u,_,_,hcol,rfl,hu,(commit_width ws').trans hlen,by rw [commit_current,hnum],?_,
    output_frame hlen hframe hf⟩
  intro p hp₁ hp₂ hp₃ hp₄
  exact (commit_retains p hp₃ ws').trans (hcols p hp₁ hp₂ hp₃ hp₄)

theorem advance_exact {N : ℕ} (A : Fin N → Fin N → Bool) (s t row : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    {w : List (Fin 2)} {v : Config advanceSize (Wide.graphSize s t)}
    (he : FirstExit advance (Wide.graphInput A s t) advanceExit (advanceStart i b tape) w v)
    (hs : BoundedTrace advance (Wide.graphInput A s t) (b+1+C*ws.length) (advanceStart i b tape) w) :
    ∃ (col : Fin N) (u : ℕ → Symbol) (ws' : List (Row C)) (f : Bool),
      A row col=true ∧ v=mapConfig rightPC (commitReturn f (Wide.graphDataAt s t row col) b u) ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ value (column rowSlot ws')=col.val ∧
      (∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=tape p) :=
  advance_exact_within A s t row i b tape ws hz hr hd hcap hl hw hm le_rfl he hs

private theorem recover_rows {t : ℕ → Symbol} {j : ℕ} {xs ys : List (Row C)}
    (h : Rows t j xs) (g : Rows t j ys) (hl : xs.length=ys.length) : xs=ys := by
  induction h generalizing ys with
  | nil => simpa using hl.symm
  | @cons j x xs hx hs ih =>
    cases g with
    | nil => simp at hl
    | cons hy htail =>
      have hp (p : Fin C) := (hx p).symm.trans (hy p)
      simp only [Counter.payload,Prod.mk.injEq,true_and] at hp
      rw [funext hp,ih htail (by simpa using hl)]

private def workTape {q n : ℕ} : Config q n → Option (ℕ → Symbol)
  | some (some (_,_,_,v)) => some v
  | _ => none

/-- On the explicitly reflexivized graph word, physical advance
implements exactly one indexed `HasArc` step. The diagonal is in
the *input word*, not built into the physical edge reader. -/
theorem indexed_advance_iff {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker) :
    let inp := Wide.graphInput (Wide.graphArc A) s t
    (∃ u ws' w f j, FirstExit advance inp advanceExit (advanceStart i b tape) w
        (mapConfig rightPC (commitReturn f j b u)) ∧
      BoundedTrace advance inp (b+1+C*ws.length) (advanceStart i b tape) w ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ value (column rowSlot ws')=col.val) ↔
          HasArc (Wide.graphDelta A) row col := by
  constructor
  · rintro ⟨u,ws',w,f,j,h,hs,hu,hlen,hvalue⟩
    obtain ⟨k,v,wv,flag,hk,he,hr',hklen,hnum,_,_⟩ :=
      advance_exact (Wide.graphArc A) s t row i b tape ws hz hr hd hcap hl hw hm h hs
    have heq : u=v := by simpa [workTape,mapConfig,commitReturn,Wide.active] using congrArg workTape he
    subst v
    have hwv := recover_rows hu hr' (hlen.trans hklen.symm)
    have hk' : k=col := Fin.ext (hnum.symm.trans ((congrArg (fun r => value (column rowSlot r)) hwv).symm.trans hvalue))
    exact (Wide.graphArc_iff A row col).mp (hk' ▸ hk)
  · intro h
    obtain ⟨u,ws',w,f,h,hs,hu,hlen,hvalue,_,_⟩ := advance_from_arc (Wide.graphArc A) s t row col i b tape ws
      hz hr hd hcap hl hw hm ((Wide.graphArc_iff A row col).mpr h)
    exact ⟨u,ws',w,f,_,h,hs,hu,hlen,hvalue⟩

end P11.Complexity.WorkTape.TwoTrack.Outgoing
