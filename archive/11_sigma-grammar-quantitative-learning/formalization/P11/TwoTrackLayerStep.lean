import P11.TwoTrackLayerBank

/-! The full physical transition between adjacent reachability
layers: reset the outer census, compute its certified count,
then commit it as the next layer's prior count. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (value)
open Wide (column)

abbrev withRoundSize := layerBankSize+(4*Round.size+1)
def withRound : Source withRoundSize 2 :=
  link (layerBankCommand false) Round.returning layerExit (fun _ => Round.returning.initial)
def withRoundExit : Fin withRoundSize → Bool := finalExit AcceptReturn.exit
def withRoundEntry {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config withRoundSize n :=
  mapConfig leftPC (layerEntry false i b t)

private theorem start_after_setup {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin layerBankSize) => Round.returning.initial) (layerDone false i b t)=
      Round.roundStart i b t := rfl

private theorem with_round_sound {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card)
    {w : List (Fin 2)} {p : Config withRoundSize (Wide.graphSize s z)}
    (h : FirstExit withRound (Wide.graphInput (Wide.graphArc A) s z) withRoundExit
      (withRoundEntry i b B.tape) w p)
    (hb : BoundedTrace withRound (Wide.graphInput (Wide.graphArc A) s z) (2*(b+1+C*W)+1)
      (withRoundEntry i b B.tape) w) :
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
      p=mapConfig rightPC (Round.roundDone j b V.tape) ∧
      Round.roundValue V=(layer (Wide.graphDelta A) source (d+1)).card ∧ Round.Keeps B V := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨x,y,a,_,v,_,rfl,h₁,_,h₂,htrace⟩ :=
    h.sequential_inverse (layerBankCommand false) Round.returning layerExit AcceptReturn.exit
      (fun _ => Round.returning.initial) inp _ _ _ hb
  obtain ⟨D,rfl,hr⟩ := layer_bank_first_return false inp i B h₁
  rw [start_after_setup] at h₂ htrace
  obtain ⟨hm,hc,hk⟩ := prepared_round_fields B D hr
  obtain ⟨j,V,rfl,ht,hK⟩ := Round.round_next_total A s z source d i D hcap hW
    ((congrArg value hk.1).trans hs) ((congrArg value hk.2.1).trans hd) ((congrArg value hk.2.2).trans hp)
    hm hc h₂ htrace
  exact ⟨j,V,rfl,ht,hk.trans hK⟩

private theorem with_round_complete {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (p : Config withRoundSize (Wide.graphSize s z)),
      FirstExit withRound inp withRoundExit (withRoundEntry i b B.tape) w p ∧
      BoundedTrace withRound inp (2*(b+1+C*W)+1) (withRoundEntry i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨w,D,_,hf,hb,hr⟩ := layer_bank_replay false inp i B
  obtain ⟨hm,hc,hk⟩ := prepared_round_fields B D hr
  obtain ⟨v,p,h₂,htrace⟩ := Round.round_return_complete A s z source d i D hcap hW
    ((congrArg value hk.1).trans hs) ((congrArg value hk.2.1).trans hd) ((congrArg value hk.2.2).trans hp)
    (by rw [hm,hc]; omega)
  have he := start_after_setup i b D.tape
  obtain ⟨hr',hb'⟩ := hf.sequential (layerBankCommand false) Round.returning layerExit AcceptReturn.exit
    (fun _ => Round.returning.initial) inp 0 (he.symm ▸ h₂) (hb.mono (by omega)) (he.symm ▸ htrace)
  exact ⟨w++0::v,_,hr',hb'⟩

abbrev commitOddSize := 2+layerBankSize
def commitOdd : Source commitOddSize 2 :=
  link enterSurvey (layerBankCommand true) enteredSurvey (fun _ => (layerBankCommand true).initial)
def commitOddExit : Fin commitOddSize → Bool := finalExit layerExit
def commitOddStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config commitOddSize n :=
  mapConfig leftPC (oddStart i b t)

private theorem layer_commit_replay {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤2*(4*(slots*W)+3)+2 ∧
      FirstExit commitOdd inp commitOddExit (commitOddStart i b B.tape) w
        (mapConfig rightPC (layerDone true i b V.tape)) ∧
      BoundedTrace commitOdd inp (2*(b+1+C*W)+1) (commitOddStart i b B.tape) w ∧
      V.rows=layerRows true B.rows := by
  obtain ⟨w,V,hl,hf,hs,hr⟩ := layer_bank_replay true inp i B
  obtain ⟨h₀,hs₀⟩ := odd_entry_trace (k:=2*(b+1+C*W)+1) inp i b B.tape (by omega)
  have hh : resumeConfig (fun (_ : Fin 2) => (layerBankCommand true).initial) (oddEnd i b B.tape)=
      layerEntry true i b B.tape := rfl
  obtain ⟨h₁,hs₁⟩ := h₀.sequential enterSurvey (layerBankCommand true) enteredSurvey layerExit
    (fun _ => (layerBankCommand true).initial) inp 0 (hh.symm ▸ hf) hs₀ (hh.symm ▸ hs.mono (by omega))
  exact ⟨[0]++0::w,V,by simp; omega,h₁,hs₁,hr⟩

private theorem layer_commit_blind {n : ℕ} (inp : Fin n → Bool) (x : Config commitOddSize n) (a d : Fin 2) :
    step commitOdd inp x a=step commitOdd inp x d := by
  rcases x with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,commitOdd,link]
  cases he : finSumFinEquiv.symm p <;> rfl

private theorem layer_commit_return {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) {w : List (Fin 2)} {p : Config commitOddSize n}
    (h : FirstExit commitOdd inp commitOddExit (commitOddStart i b B.tape) w p) :
    ∃ V : Bank N b W, p=mapConfig rightPC (layerDone true i b V.tape) ∧ V.rows=layerRows true B.rows := by
  obtain ⟨_,V,_,ht,_,hr⟩ := layer_commit_replay inp i B
  exact ⟨V,h.same_result (layer_commit_blind inp) ht,hr⟩

abbrev layerStepSize := withRoundSize+commitOddSize
def layerStep : Source layerStepSize 2 :=
  link withRound commitOdd withRoundExit (fun _ => commitOdd.initial)
def layerStepExit : Fin layerStepSize → Bool := finalExit commitOddExit
def layerStepStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config layerStepSize n :=
  mapConfig leftPC (withRoundEntry i b t)

def layerStepDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config layerStepSize n :=
  mapConfig rightPC (mapConfig rightPC (layerDone true i b t))

private theorem start_after_round {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin withRoundSize) => commitOdd.initial)
      (mapConfig rightPC (Round.roundDone i b t))=commitOddStart i b t := rfl

theorem layer_step_sound {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W) (hfit : d+1<2^W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card)
    {w : List (Fin 2)} {p : Config layerStepSize (Wide.graphSize s z)}
    (h : FirstExit layerStep (Wide.graphInput (Wide.graphArc A) s z) layerStepExit
      (layerStepStart i b B.tape) w p)
    (hb : BoundedTrace layerStep (Wide.graphInput (Wide.graphArc A) s z) (2*(b+1+C*W)+1)
      (layerStepStart i b B.tape) w) :
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W), p=layerStepDone j b V.tape ∧
      value (column sourceSlot V.rows)=source.val ∧ value (column depthSlot V.rows)=d+1 ∧
      value (column priorSlot V.rows)=(layer (Wide.graphDelta A) source (d+1)).card := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨x,y,a,_,v,_,rfl,h₁,ht,h₂,_⟩ :=
    h.sequential_inverse withRound commitOdd withRoundExit commitOddExit
      (fun _ => commitOdd.initial) inp _ _ _ hb
  obtain ⟨j,D,rfl,hc,hk⟩ := with_round_sound A s z source d i B hcap hW hs hd hp h₁ ht
  rw [start_after_round] at h₂
  obtain ⟨V,rfl,hr⟩ := layer_commit_return inp j D h₂
  have hD : value (column depthSlot D.rows)=d := (congrArg value hk.2.1).trans hd
  obtain ⟨hd',hp',hs'⟩ := committed_round_fields D V hr (by rwa [hD])
  exact ⟨j,V,rfl,(congrArg value hs').trans ((congrArg value hk.1).trans hs),
    hd'.trans (congrArg (·+1) hD),hp'.trans hc⟩

theorem layer_step_complete {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (p : Config layerStepSize (Wide.graphSize s z)),
      FirstExit layerStep inp layerStepExit (layerStepStart i b B.tape) w p ∧
      BoundedTrace layerStep inp (2*(b+1+C*W)+1) (layerStepStart i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨w,p,h,hb⟩ := with_round_complete A s z source d i B hcap hW hs hd hp
  obtain ⟨j,D,rfl,_,_⟩ := with_round_sound A s z source d i B hcap hW hs hd hp h hb
  obtain ⟨v,V,_,h₂,ht,_⟩ := layer_commit_replay inp j D
  have he := start_after_round j b D.tape
  obtain ⟨hr,htrace⟩ := h.sequential withRound commitOdd withRoundExit commitOddExit
    (fun _ => commitOdd.initial) inp 0 (he.symm ▸ h₂) hb (he.symm ▸ ht)
  exact ⟨w++0::v,layerStepDone j b V.tape,hr,htrace⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
