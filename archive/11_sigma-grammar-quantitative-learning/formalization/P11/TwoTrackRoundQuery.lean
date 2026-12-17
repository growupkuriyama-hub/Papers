import P11.TwoTrackRoundPrepare

/-! One verified outer-round query. The caller only supplies the
live vertex, prior layer count and immutable settings. The routine
initializes its own inner count, index and flag before running the
returning physical census and yields the same live outer data. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (value)
open Wide (column)

abbrev roundCheckSize := 4*Wide.size slots+(4*ctl .edge+1)

def roundCheck (f : Bool) : Source roundCheckSize 2 :=
  link roundPrep (returning .edge f) roundPrepExit (fun _ => (returning .edge f).initial)

def roundCheckExit : Fin roundCheckSize → Bool := finalExit AcceptReturn.exit

def roundCheckStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config roundCheckSize n := mapConfig leftPC (roundPrepStart i b t)

def roundCheckPC : Fin roundCheckSize := rightPC AcceptReturn.returnPC

def roundCheckDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config roundCheckSize n :=
  some (some (roundCheckPC,i,2*b+1,t))

private theorem query_prepared_start {n : ℕ} (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin (4*Wide.size slots)) => (returning .edge f).initial) (roundPrepDone i b t)=
      returningStart .edge f 0 i b t := rfl

/-- A first return of the physical query certifies the claimed bit
and preserves all five outer registers. It cannot return on a wrong
guessed bit, regardless of the supplied physical choices. -/
theorem round_check_sound {N b W : ℕ} (f : Bool) (A : Fin N → Fin N → Bool)
    (s z source query : Fin N) (depth : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=query.val)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source depth).card)
    {w : List (Fin 2)} {o : Config roundCheckSize (Wide.graphSize s z)}
    (h : FirstExit (roundCheck f) (Wide.graphInput (Wide.graphArc A) s z) roundCheckExit
      (roundCheckStart i b B.tape) w o)
    (hb : BoundedTrace (roundCheck f) (Wide.graphInput (Wide.graphArc A) s z) (2*(b+1+C*W)+1)
      (roundCheckStart i b B.tape) w) :
    (f=true ↔ Walk (Wide.graphDelta A) query (depth+1) source) ∧
      ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
        o=roundCheckDone j b V.tape ∧ Protected B V := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨x,y,a,_,v,_,rfl,h₁,_,h₂,htrace⟩ :=
    h.sequential_inverse roundPrep (returning .edge f) roundPrepExit AcceptReturn.exit
      (fun _ => (returning .edge f).initial) inp _ _ _ hb
  obtain ⟨D,rd,hix,hc,hflag,hp'⟩ := round_prepare_first_return inp i B h₁
  rw [rd,query_prepared_start] at h₂ htrace
  have hs' : value (column sourceSlot D.rows)=source.val :=
    (congrArg value (hp' _ (by decide) (by decide) (by decide) ⟨0,rfl⟩)).trans hs
  have hd' : value (column depthSlot D.rows)=depth :=
    (congrArg value (hp' _ (by decide) (by decide) (by decide) ⟨1,rfl⟩)).trans hd
  have hy' : value (column querySlot D.rows)=query.val :=
    (congrArg value (hp' _ (by decide) (by decide) (by decide) ⟨5,rfl⟩)).trans hy
  have hprev : value (column priorSlot D.rows)=(layer (Wide.graphDelta A) source depth).card :=
    (congrArg value (hp' _ (by decide) (by decide) (by decide) ⟨7,rfl⟩)).trans hp
  have hbit := (prepared_return_edge_iff f A s z source query depth i D
    hcap hW hs' hd' hy' hprev hix hc hflag).mp ⟨v,y,h₂,htrace⟩
  have hbudget : ordinalCount D≤N := by unfold ordinalCount; rw [hix,hc]; omega
  obtain ⟨j,V,rfl,hframe⟩ :=
    protected_at_return .edge f A s z source query depth i D hcap hW hs' hd' hy' hbudget h₂ htrace
  exact ⟨hbit,j,V,rfl,hp'.trans hframe⟩

theorem round_check_complete {N b W : ℕ} (f : Bool) (A : Fin N → Fin N → Bool)
    (s z source query : Fin N) (depth : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=query.val)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source depth).card)
    (hbit : f=true ↔ Walk (Wide.graphDelta A) query (depth+1) source) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (o : Config roundCheckSize (Wide.graphSize s z)), FirstExit (roundCheck f) inp roundCheckExit (roundCheckStart i b B.tape) w o ∧
      BoundedTrace (roundCheck f) inp (2*(b+1+C*W)+1) (roundCheckStart i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨w,D,_,h₁,hb,hix,hc,hflag,hp'⟩ := round_prepare_replay inp i B
  have hs' : value (column sourceSlot D.rows)=source.val :=
    (congrArg value (hp' _ (by decide) (by decide) (by decide) ⟨0,rfl⟩)).trans hs
  have hd' : value (column depthSlot D.rows)=depth :=
    (congrArg value (hp' _ (by decide) (by decide) (by decide) ⟨1,rfl⟩)).trans hd
  have hy' : value (column querySlot D.rows)=query.val :=
    (congrArg value (hp' _ (by decide) (by decide) (by decide) ⟨5,rfl⟩)).trans hy
  have hprev : value (column priorSlot D.rows)=(layer (Wide.graphDelta A) source depth).card :=
    (congrArg value (hp' _ (by decide) (by decide) (by decide) ⟨7,rfl⟩)).trans hp
  obtain ⟨v,y,h₂,htrace⟩ := (prepared_return_edge_iff f A s z source query depth i D
    hcap hW hs' hd' hy' hprev hix hc hflag).mpr hbit
  have hr := query_prepared_start f i b D.tape
  obtain ⟨he,hb'⟩ := h₁.sequential roundPrep (returning .edge f) roundPrepExit AcceptReturn.exit
    (fun _ => (returning .edge f).initial) inp 0 (hr.symm ▸ h₂) (hb.mono (by omega)) (hr.symm ▸ htrace)
  exact ⟨w++0::v,_,he,hb'⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
