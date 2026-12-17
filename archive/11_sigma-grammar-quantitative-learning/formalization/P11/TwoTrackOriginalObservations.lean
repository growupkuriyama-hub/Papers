import P11.TwoTrackFirstExitLink
import P11.TwoTrackLookupObservation
import P11.TwoTrackBankControllerReplay

/-! Observe the packed work bit and the original input symbol called
for by one source configuration. The bit controller preserves the
addressed input head, so the next control can read the same actual
symbol without trusting a second copy or an oracle. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (column)

abbrev originalReadTailSize := 2+packedReadSize
abbrev originalReadSize := Wide.lookupSize slots+originalReadTailSize

def originalReadTail (r : AddressedPatch) : Source originalReadTailSize 2 :=
  link (singleChoice Wide.advanceEntry 2) (packedReadCommand r) Wide.entryExit
    (fun _ => (packedReadCommand r).initial)

def originalReadCommand (r : AddressedPatch) (inputAddr inputScratch : Fin slots) :
    Source originalReadSize 2 :=
  link (singleChoice (Wide.lookup (ev zero) inputAddr inputScratch) 2)
    (originalReadTail r) Wide.lookupExit (fun _ => (originalReadTail r).initial)

def originalReadExit : Fin originalReadSize → Bool := rightExit (rightExit packedReadExit)

def originalReadStart {n : ℕ} (inputAddr : Fin slots) (i : Fin (n+2)) (base : ℕ)
    (t : ℕ → Symbol) : Config originalReadSize n :=
  mapConfig leftPC (Wide.lookupStart inputAddr i (2*(base+1)) t)

def originalReadDone {n : ℕ} (r : AddressedPatch) (f : Bool) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) : Config originalReadSize n :=
  mapConfig rightPC (mapConfig rightPC (packedReadDone r f i base t))

private theorem advance_entry {n base : ℕ} (inp : Fin n → Bool) (j : Fin (n+2))
    (t : ℕ → Symbol) (hm : t base=marker) (k : ℕ) (hk : base+1≤k) :
    FirstExit (singleChoice Wide.advanceEntry 2) inp Wide.entryExit
      (Wide.entryState 0 j base t) [0] (Wide.entryState 1 j (base+1) t) ∧
    BoundedTrace (singleChoice Wide.advanceEntry 2) inp k (Wide.entryState 0 j base t) [0] := by
  have h : step (singleChoice Wide.advanceEntry 2) inp (Wide.entryState 0 j base t) 0=
      Wide.entryState 1 j (base+1) t := by
    simp only [singleChoice_step]
    simp [step,Wide.advanceEntry,Wide.entryState,hm,move,moveNat,Counter.put_same]
    rw [←hm,Counter.put_same]
  refine ⟨.more rfl ?_,.cons (by change base≤k; omega) ?_⟩
  · rw [h]; exact .done rfl
  · rw [h]; exact .nil hk

structure InputQuerySlots (r : AddressedPatch) where
  address : Fin slots
  scratch : Fin slots
  notZero : ev zero≠scratch
  notDim : ev dim≠scratch
  notAddress : address≠scratch
  notIndex : r.patch.index≠scratch
  notWidth : r.width≠scratch
  notTarget : r.patch.target≠scratch

/-- Both ambient observations are tied to the actual addressed
heads. No configuration-graph bit is materialized on the work tape. -/
theorem original_observations_replay {n N base W : ℕ} (r : AddressedPatch)
    (a : InputQuerySlots r) (inp : Fin n → Bool) (i goal : Fin (n+2))
    (B : Bank N base W) (j : ℕ) (hj : j<W)
    (hAddr : value (column a.address B.rows)=goal.val)
    (hIdx : value (column r.patch.index B.rows)=j)
    (hWidth : value (column r.width B.rows)=W-1) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤4*(slots*W)+i.val+10+
        (goal.val+1+2*(W-j)+3)*(4*(slots*W)+3) ∧
      FirstExit (originalReadCommand r a.address a.scratch) inp originalReadExit
        (originalReadStart a.address i base B.tape) w
        (originalReadDone r ((value (column r.patch.target B.rows)).testBit j) goal base V.tape) ∧
      BoundedTrace (originalReadCommand r a.address a.scratch) inp (2*(base+1+C*W))
        (originalReadStart a.address i base B.tape) w ∧
      ∀ p, p≠a.scratch → p≠r.patch.reverseIndex → p≠r.patch.copy →
        column p V.rows=column p B.rows := by
  let d := 2*base+1
  let bound := 2*(base+1+C*W)
  have hp : d+1=2*(base+1) := by dsimp [d]; omega
  have he : d+1+slots*W=bound := by
    change 2*base+1+1+(2*C)*W=2*(base+1+C*W)
    ring
  obtain ⟨as,t,ws,hc,hx,hb,hrows,hlen,hframe,hout⟩ :=
    Wide.lookup_observation_first_exit (ev zero) a.address a.scratch a.notZero
      inp i goal d B.tape B.rows hAddr B.zeroed B.leftPartner
      (by rw [hp]; exact B.layout) (by rw [B.width,he]; simpa only [B.width] using B.right)
  rw [B.width] at hc hb hlen hout
  rw [he] at hb
  let B' : Bank N base W := by
    refine ⟨t,ws,hlen,?_,?_,?_,?_,?_,?_⟩
    · rw [hout _ (.inl (by dsimp [d]; omega))]; exact B.left
    · rw [hout _ (.inl le_rfl)]; exact B.leftPartner
    · rwa [hp] at hrows
    · rw [hlen]
      change t bound=marker
      rw [←he,hout _ (.inr (by omega)),he]
      simpa only [B.width] using B.right
    · rw [hframe _ a.notZero,B.zeroed]
    · rw [hframe _ a.notDim,B.dimension]
  have hj' : value (column r.patch.index B'.rows)=j := by
    change value (column r.patch.index ws)=j
    rwa [hframe _ a.notIndex]
  have hw' : value (column r.width B'.rows)=W-1 := by
    change value (column r.width ws)=W-1
    rwa [hframe _ a.notWidth]
  obtain ⟨bs,V,hc',hx',hb',hframe'⟩ := packed_read_replay r inp goal B' j hj hj' hw'
  have hbit : (value (column r.patch.target B'.rows)).testBit j=
      (value (column r.patch.target B.rows)).testBit j := by
    change (value (column r.patch.target ws)).testBit j=_
    rw [hframe _ a.notTarget]
  rw [hbit] at hx'
  obtain ⟨ht,hbt⟩ := advance_entry (base:=d) inp goal t B'.leftPartner bound (by rw [←he]; omega)
  let cont := fun (_ : Fin 2) => (packedReadCommand r).initial
  have hs1 : resumeConfig cont (Wide.entryState 1 goal (d+1) t)=packedReadStart r goal base t := by
    rw [hp]
    rfl
  have hxt := ht.chain_first (singleChoice Wide.advanceEntry 2) (packedReadCommand r)
    Wide.entryExit cont packedReadExit inp 0 (hs1.symm ▸ hx')
  obtain ⟨hbt',_⟩ := ht.chain_bounded (singleChoice Wide.advanceEntry 2) (packedReadCommand r)
    Wide.entryExit cont inp 0 hbt (hs1.symm ▸ hb')
  change FirstExit (originalReadTail r) inp (rightExit packedReadExit)
    (mapConfig leftPC (Wide.entryState 0 goal d t)) ([0]++0::bs) _ at hxt
  change BoundedTrace (originalReadTail r) inp bound
    (mapConfig leftPC (Wide.entryState 0 goal d t)) ([0]++0::bs) at hbt'
  obtain ⟨hlr,hlb⟩ := hx.singleChoice hb (0 : Fin 2)
  let cont₂ := fun (_ : Fin (Wide.lookupSize slots)) => (originalReadTail r).initial
  have hs2 : resumeConfig cont₂ (Wide.lookupObserved (C:=slots) (readInput inp goal) goal d t)=
      mapConfig leftPC (Wide.entryState 0 goal d t) := rfl
  have hFirst := hlr.chain_first _ (originalReadTail r) Wide.lookupExit cont₂
    (rightExit packedReadExit) inp 0 (hs2.symm ▸ hxt)
  obtain ⟨hBound,_⟩ := hlr.chain_bounded _ (originalReadTail r) Wide.lookupExit cont₂ inp 0
    hlb (hs2.symm ▸ hbt')
  rw [hp] at hFirst hBound
  refine ⟨List.replicate as.length 0++0::([0]++0::bs),V,?_,hFirst,hBound,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    simp only [Nat.add_mul] at hc hc' ⊢
    omega
  · intro p hs h1 h2
    exact (hframe' p h1 h2).trans (hframe p hs)

theorem originalRead_action_blind (r : AddressedPatch) (a scratch : Fin slots) :
    ∀ p x b c d, (originalReadCommand r a scratch).action p x b c=
      (originalReadCommand r a scratch).action p x b d := by
  unfold originalReadCommand
  apply link_action_blind
  · intros; rfl
  · unfold originalReadTail
    apply link_action_blind
    · intros; rfl
    · intros; rfl

/-- Every actual first return gives the same addressed heads, bit,
and preserved registers, not just the exhibited execution. -/
theorem original_observations_first_return {n N base W : ℕ} (r : AddressedPatch)
    (a : InputQuerySlots r) (inp : Fin n → Bool) (i goal : Fin (n+2))
    (B : Bank N base W) (j : ℕ) (hj : j<W)
    (hAddr : value (column a.address B.rows)=goal.val)
    (hIdx : value (column r.patch.index B.rows)=j)
    (hWidth : value (column r.width B.rows)=W-1)
    {w : List (Fin 2)} {p : Config originalReadSize n}
    (h : FirstExit (originalReadCommand r a.address a.scratch) inp originalReadExit
      (originalReadStart a.address i base B.tape) w p) :
    ∃ V : Bank N base W,
      p=originalReadDone r ((value (column r.patch.target B.rows)).testBit j) goal base V.tape ∧
      ∀ p, p≠a.scratch → p≠r.patch.reverseIndex → p≠r.patch.copy →
        column p V.rows=column p B.rows := by
  obtain ⟨_,V,_,he,_,hf⟩ := original_observations_replay r a inp i goal B j hj hAddr hIdx hWidth
  exact ⟨V,h.same_result (step_blind_of_action _ inp (originalRead_action_blind r a.address a.scratch)) he,hf⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
