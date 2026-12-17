import P11.TwoTrackWalkExact

/-! Witness accounting of the physical countdown walk. Each command
is metered in literal virtual-tape transitions; each such transition
takes four binary instructions. Bounds are independent of choices
not needed by a successful witness. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open CommandLoop
open Counter (marker value)
open Wide (Row Rows column)

def arithCost (W : ℕ) : ℕ := 4*(C*W)+3
def walkCost (n W r : ℕ) : ℕ := r*(arithCost W+advanceCost n W+1)+2*arithCost W

private theorem call_replay {n k : ℕ} (inp : Fin n → Bool) (p : Fin 3)
    {s t : Config walkControlSize n} {w : List (Fin 2)} {r : Result 3 walkControlSize n}
    (h : FirstExit (walkDriver.cmd p) inp (walkDriver.exit p) s w t)
    (hs : BoundedTrace (walkDriver.cmd p) inp k s w)
    (he : resume walkDriver inp p t 0=r) (hb : head r.lower≤k) :
    BoundedTrace (program walkDriver) inp k (mapConfig (pc p) s) (w++[0]) ∧
      read (step (program walkDriver) inp) (mapConfig (pc p) s) (w++[0])=r.lower := by
  obtain ⟨hr,ht⟩ := lift_prefix walkDriver inp p h.before hs
  have hx := returned_step walkDriver inp p _ 0 h.at_end
  rw [he] at hx
  refine ⟨ht.append ?_,by rw [read_append,hr,read_cons,hx]; rfl⟩
  rw [hr]
  apply BoundedTrace.cons
  · rw [←hr]; exact last_head ht
  · rw [hx]; exact .nil hb

private theorem dec_resume {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (f : Bool) :
    resume walkDriver inp 0 (arithReturn 0 decrement decBlock f i b t) 0 =
      .regular (if f then 2 else 1) (siteStart (if f then 2 else 1) i b t) := by
  cases f <;> simp [arithReturn,walkDriver,blocks,resume,arithmeticBlock,Wide.active,
    mapConfig,walkBranch,move,moveNat,siteStart,flagLabel]

private theorem cmp_resume {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) :
    resume walkDriver inp 2 (arithReturn 2 compareTarget cmpBlock false i b t) 0=.accept := by
  simp [arithReturn,walkDriver,blocks,resume,arithmeticBlock,Wide.active,mapConfig,walkBranch,flagLabel]

private theorem adv_resume {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (f : Bool) :
    resume walkDriver inp 1 (advPadded (mapConfig rightPC (commitReturn f i b t))) 0=
      .regular 0 (siteStart 0 i b t) := by
  simp [advPadded,walkDriver,blocks,resume,advanceBlock,commitReturn,Wide.active,mapConfig,rightPC,
    advanceExit,finalExit,Wide.exit,walkBranch,move,moveNat,siteStart]

private theorem dec_replay {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤k) :
    let f := (decrement.effect ws).1
    ∃ u w, w.length≤arithCost ws.length ∧ Rows u (b+1) (decrement.effect ws).2 ∧
      (∀ c, c≤b ∨ b+C*ws.length<c → u c=t c) ∧
      BoundedTrace (program walkDriver) inp k (mapConfig (pc (0 : Fin 3)) (siteStart 0 i b t)) w ∧
      read (step (program walkDriver) inp) (mapConfig (pc (0 : Fin 3)) (siteStart 0 i b t)) w=
        mapConfig (pc (if f then 2 else 1)) (siteStart (if f then 2 else 1) i b u) := by
  obtain ⟨u,w,hc,he,hs,hu,hf⟩ := arith_padded_first inp 0 decrement decBlock i b t ws hl hw hm hk
  obtain ⟨hw',hr⟩ := call_replay inp 0 he hs (dec_resume inp i b u _)
    (show b+1≤k from by omega)
  exact ⟨u,w++[0],by simp [arithCost]; omega,hu,hf,hw',hr⟩

private theorem cmp_replay {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤k) (heq : value (column rowSlot ws)=value (column target ws)) :
    ∃ w, w.length≤arithCost ws.length ∧
      BoundedTrace (program walkDriver) inp k (mapConfig (pc (2 : Fin 3)) (siteStart 2 i b t)) w ∧
      read (step (program walkDriver) inp) (mapConfig (pc (2 : Fin 3)) (siteStart 2 i b t)) w=none := by
  obtain ⟨u,w,hc,he,hs,_,_⟩ := arith_padded_first inp 2 compareTarget cmpBlock i b t ws hl hw hm hk
  rw [(compare_target_iff ws).mpr heq] at he
  obtain ⟨hw',hr⟩ := call_replay inp 2 he hs (cmp_resume inp i b u) (Nat.zero_le k)
  exact ⟨w++[0],by simp [arithCost]; omega,hw',hr⟩

private theorem adv_replay {N k : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length≤k) (hedge : A row col=true) :
    let inp := Wide.graphInput A s t
    ∃ u ws' w, w.length≤advanceCost (Wide.graphSize s t) ws.length+1 ∧
      BoundedTrace (program walkDriver) inp k (mapConfig (pc (1 : Fin 3)) (siteStart 1 i b tape)) w ∧
      read (step (program walkDriver) inp) (mapConfig (pc (1 : Fin 3)) (siteStart 1 i b tape)) w=
        mapConfig (pc (0 : Fin 3)) (siteStart 0 (Wide.graphDataAt s t row col) b u) ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ value (column rowSlot ws')=col.val ∧
      (∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=tape p) := by
  let inp := Wide.graphInput A s t
  obtain ⟨u,ws',w,f,hcost,hr,hs,hu,hlen,hv,hkeep,hf⟩ := advance_from_arc_costed A s t row col i b tape ws
    hz hr hd hcap hl hw hm hedge
  have hb := (padded_block_returns (k:=k) walkBlock fits_walkBlock 0 1 walkBranch inp
    (advanceStart i b tape) (mapConfig rightPC (commitReturn f (Wide.graphDataAt s t row col) b u)) w).mpr
    ⟨by simpa only [advBlock,advanceBlock_exit] using hr,hs.mono hk⟩
  obtain ⟨hb',hr'⟩ := call_replay inp 1 hb.1 hb.2 (adv_resume inp (Wide.graphDataAt s t row col) b u f)
    (show b+1≤k from by omega)
  exact ⟨u,ws',w++[0],by simpa using Nat.succ_le_succ hcost,hb',hr',hu,hlen,hv,hkeep,hf⟩

/-- The successful witness time is uniformly polynomial in explicit
graph length, register width, and the permitted number of moves. -/
theorem countdown_costed {N : ℕ} (A : Fin N → Fin N → Bool) (s t goal : Fin N) (b bound : ℕ)
    {m : ℕ} {row : Fin N} (hwalk : ExactWalk A goal m row) (i : Fin (Wide.graphSize s t+2))
    (tape : ℕ → Symbol) (ws : List (Row C))
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hk : b+1+C*ws.length=bound) (hcap : Wide.graphSize s t<2^ws.length)
    (hz : value (column zero ws)=0) (hN : value (column dim ws)=N)
    (hrow : value (column rowSlot ws)=row.val) (hgoal : value (column target ws)=goal.val)
    (hfuel : value (column fuel ws)=m) :
    let inp := Wide.graphInput (Wide.graphArc A) s t
    let start := mapConfig (pc (0 : Fin 3)) (siteStart 0 i b tape)
    ∃ w, w.length≤walkCost (Wide.graphSize s t) ws.length m ∧
      BoundedTrace (program walkDriver) inp bound start w ∧
      read (step (program walkDriver) inp) start w=none := by
  let inp := Wide.graphInput (Wide.graphArc A) s t
  induction hwalk generalizing i tape ws with
  | done =>
    obtain ⟨u,w,hcost,hrows,hframe,hspace,hread⟩ := dec_replay inp i b tape ws hl hw hm hk.le
    let vs := (decrement.effect ws).2
    have hwidth : vs.length=ws.length := Wide.eval_length ..
    have hl' := (hframe b (.inl le_rfl)).trans hl
    have hm' : u (b+1+C*vs.length)=marker := by rw [hwidth,hframe _ (.inr (by omega)),hm]
    have he : value (column rowSlot vs)=value (column target vs) := by
      rw [decrement_frame ws rowSlot (by decide),decrement_frame ws target (by decide),hrow,hgoal]
    obtain ⟨z,hzcost,hs',hr'⟩ := cmp_replay inp i b u vs hl' hrows hm' (by rw [hwidth,hk]) he
    simp only [(decrement_zero_iff ws hz).mpr hfuel,if_pos rfl,if_true] at hread
    rw [hwidth] at hzcost
    refine ⟨w++z,?_,hspace.append (hread.symm ▸ hs'),by rw [read_append,hread,hr']⟩
    simp only [List.length_append,walkCost,Nat.zero_mul,Nat.zero_add]
    omega
  | @step m row q harc _ ih =>
    obtain ⟨u,w,hwcost,hrows,hframe,hspace,hread⟩ := dec_replay inp i b tape ws hl hw hm hk.le
    let vs := (decrement.effect ws).2
    have hwidth : vs.length=ws.length := Wide.eval_length ..
    have hl' := (hframe b (.inl le_rfl)).trans hl
    have hm' : u (b+1+C*vs.length)=marker := by rw [hwidth,hframe _ (.inr (by omega)),hm]
    have hf : (decrement.effect ws).1=false := by
      have hn : (decrement.effect ws).1≠true := fun hh => by
        have he := (decrement_zero_iff ws hz).mp hh
        omega
      simpa only [Bool.not_eq_true] using hn
    simp only [hf,Bool.false_eq_true,if_false] at hread
    have hz' : value (column zero vs)=0 :=
      (congrArg value (decrement_frame ws zero (by decide))).trans hz
    have hd' : value (column dim vs)=N :=
      (congrArg value (decrement_frame ws dim (by decide))).trans hN
    have hr' : value (column rowSlot vs)=row.val :=
      (congrArg value (decrement_frame ws rowSlot (by decide))).trans hrow
    have hg' : value (column target vs)=goal.val :=
      (congrArg value (decrement_frame ws target (by decide))).trans hgoal
    have hm'v : value (column fuel vs)=m := by
      have hx := decrement_value ws hz hf
      change value (column fuel vs)+1=value (column fuel ws) at hx
      omega
    obtain ⟨v,rv,z,hzcost,hzsp,hzr,hrows',hlen,hn,hkeep,houtside⟩ := adv_replay
      (Wide.graphArc A) s t row q i b u vs hz' hr' hd' (by rwa [hwidth]) hl' hrows hm'
      (by rw [hwidth,hk]) ((Wide.graphArc_iff A row q).mpr harc)
    have hl'' := (houtside b (.inl le_rfl)).trans hl'
    have hm'' : v (b+1+C*rv.length)=marker := by rw [hlen,houtside _ (.inr (by omega)),hm']
    have hk' : b+1+C*rv.length=bound := by rw [hlen,hwidth,hk]
    have hcap' : Wide.graphSize s t<2^rv.length := by rwa [hlen,hwidth]
    obtain ⟨x,hxcost,hxsp,hxr⟩ := ih (Wide.graphDataAt s t row q) v rv hl'' hrows' hm'' hk' hcap'
      (by rw [hkeep zero (by decide) (by decide) (by decide) (by decide),hz'])
      (by rw [hkeep dim (by decide) (by decide) (by decide) (by decide),hd']) hn
      (by rw [hkeep target (by decide) (by decide) (by decide) (by decide),hg'])
      (by rw [hkeep fuel (by decide) (by decide) (by decide) (by decide),hm'v])
    rw [hlen,hwidth] at hxcost
    rw [hwidth] at hzcost
    refine ⟨(w++z)++x,?_,(hspace.append (hread.symm ▸ hzsp)).append ?_,?_⟩
    · simp only [List.length_append,walkCost,Nat.succ_mul] at hxcost ⊢
      omega
    · rw [read_append,hread,hzr]; exact hxsp
    · rw [read_append,read_append,hread,hzr,hxr]

theorem compiled_walk_time {N : ℕ} (A : Fin N → Fin N → Bool) (s t row goal : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b m : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hcap : Wide.graphSize s t<2^ws.length) (hz : value (column zero ws)=0)
    (hN : value (column dim ws)=N) (hrow : value (column rowSlot ws)=row.val)
    (hgoal : value (column target ws)=goal.val) (hfuel : value (column fuel ws)=m) :
    let inp := Wide.graphInput (Wide.graphArc A) s t
    let M := compile (program walkDriver)
    let start := encode (mapConfig (pc (0 : Fin 3)) (walkStart i b tape))
    (∃ w, w.length≤4*walkCost (Wide.graphSize s t) ws.length m ∧
      Within M inp (2*(b+1+C*ws.length)+1) start w ∧ read (unboundedStep M inp) start w=none) ↔
    Walk (Wide.graphDelta A) goal m row := by
  constructor
  · rintro ⟨w,_,hw',hr⟩
    exact (compiled_walk_iff A s t row goal i b m tape ws hl hw hm hcap hz hN hrow hgoal hfuel).mp
      ⟨w,hw',hr⟩
  · intro h
    have he := (exact_walk_iff A goal row m).mpr h
    obtain ⟨w,hc,hs,hres⟩ := countdown_costed A s t goal b _ he i tape ws hl hw hm rfl
      hcap hz hN hrow hgoal hfuel
    exact ⟨expand w,by rw [Counter.expand_length]; exact Nat.mul_le_mul_left 4 hc,
      hs.expand,by rw [read_expand]; change encode (read _ (mapConfig (pc (0 : Fin 3)) (siteStart 0 i b tape)) w)=none; rw [hres]; rfl⟩

end P11.Complexity.WorkTape.TwoTrack.Outgoing
