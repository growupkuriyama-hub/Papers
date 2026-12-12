import P11.TwoTrackOriginalObservations
import P11.TwoTrackPackedControlDecode
import P11.TwoTrackTaggedControl

/-! A prepared live configuration gives exactly three observations:
its finite control, its original input symbol, and its work bit.
Even an invalid control number gets a distinct finite tag, rather
than being reinterpreted as a valid source state. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (column)

abbrev decodedReadSize (q : ℕ) := ordinalDecoderSize q+(q+1)*originalReadSize

def decodeReturnTag (q : ℕ) (p : Fin (ordinalDecoderSize q)) : Fin (q+1) :=
  let p₀ := ((finProdFinEquiv (m:=ordinalDecoderNodes q) (n:=Wide.size slots)).symm p).1
  match (finSumFinEquiv (m:=q) (n:=q+1)).symm p₀ with
  | .inl _ => decodedOrdinal q q
  | .inr z => z

@[simp] theorem decodeReturnTag_right {q : ℕ} (t : Fin (q+1)) (p : Fin (Wide.size slots)) :
    decodeReturnTag q (Wide.drivePC (rightPC t) p)=t := by
  simp [decodeReturnTag,Wide.drivePC,rightPC]

def decodedReadResume {q : ℕ} (r : AddressedPatch) (a : InputQuerySlots r)
    (p : Fin (ordinalDecoderSize q)) : Fin ((q+1)*originalReadSize) :=
  tagPC (decodeReturnTag q p) (originalReadCommand r a.address a.scratch).initial

def decodedReadCommand (q : ℕ) (hq : 0<q) (counter : Fin slots)
    (r : AddressedPatch) (a : InputQuerySlots r) : Source (decodedReadSize q) 2 :=
  let m := originalReadCommand r a.address a.scratch
  link (ordinalDecoderCommand q hq counter) (tagged (decodedOrdinal q q) m)
    ordinalPhysicalExit (decodedReadResume r a)

def decodedReadExit {q : ℕ} : Fin (decodedReadSize q) → Bool :=
  rightExit (tagExit originalReadExit)

def decodedReadStart {q n : ℕ} (hq : 0<q) (counter : Fin slots)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) : Config (decodedReadSize q) n :=
  mapConfig leftPC (ordinalDecoderStart hq counter i base t)

def decodedReadDone {q n : ℕ} (tag : Fin (q+1)) (r : AddressedPatch) (bit : Bool)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) : Config (decodedReadSize q) n :=
  mapConfig rightPC (mapConfig (tagPC tag) (originalReadDone r bit i base t))

structure ControlObservationSlots {r : AddressedPatch} (a : InputQuerySlots r) where
  counter : Fin slots
  notZero : ev zero≠counter
  notDim : ev dim≠counter
  notAddress : a.address≠counter
  notIndex : r.patch.index≠counter
  notWidth : r.width≠counter
  notTarget : r.patch.target≠counter

private theorem decoded_link_entry {q n : ℕ} (hq : 0<q) (counter : Fin slots)
    (r : AddressedPatch) (a : InputQuerySlots r) (v : ℕ) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) :
    resumeConfig (decodedReadResume r a) (ordinalDecoderDone hq counter v i base t)=
      mapConfig (tagPC (decodedOrdinal q v)) (originalReadStart a.address i base t) := by
  change some (some (tagPC (decodeReturnTag q (Wide.drivePC
    (rightPC (decodedOrdinal q v)) _)) _,i,2*(base+1),t))=_
  rw [decodeReturnTag_right]
  rfl

/-- Reading a prepared configuration produces a calibrated finite
control tag and both literal observations without storing an
adjacency matrix. The head at return is the addressed input head. -/
theorem decoded_observations_replay {q n N base W : ℕ} (hq : 0<q) (r : AddressedPatch)
    (a : InputQuerySlots r) (c : ControlObservationSlots a)
    (inp : Fin n → Bool) (i goal : Fin (n+2)) (B : Bank N base W)
    (j : ℕ) (hj : j<W) (hAddr : value (column a.address B.rows)=goal.val)
    (hIdx : value (column r.patch.index B.rows)=j) (hWidth : value (column r.width B.rows)=W-1) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤4*(slots*W)+i.val+11+
        (q+goal.val+1+2*(W-j)+3)*(4*(slots*W)+3) ∧
      FirstExit (decodedReadCommand q hq c.counter r a) inp decodedReadExit
        (decodedReadStart hq c.counter i base B.tape) w
        (decodedReadDone (decodedOrdinal q (value (column c.counter B.rows)))
          r ((value (column r.patch.target B.rows)).testBit j) goal base V.tape) ∧
      BoundedTrace (decodedReadCommand q hq c.counter r a) inp (2*(base+1+C*W))
        (decodedReadStart hq c.counter i base B.tape) w ∧
      ∀ p, p≠c.counter → p≠a.scratch → p≠r.patch.reverseIndex → p≠r.patch.copy →
        column p V.rows=column p B.rows := by
  obtain ⟨xs,U,hcl,hcf,hcs,hcF⟩ := ordinal_decoder_replay hq c.counter c.notZero c.notDim inp i B
  obtain ⟨ys,V,hrl,hrf,hrs,hrF⟩ := original_observations_replay r a inp i goal U j hj
    (by rwa [hcF _ c.notAddress]) (by rwa [hcF _ c.notIndex]) (by rwa [hcF _ c.notWidth])
  rw [hcF _ c.notTarget] at hrf
  let v := value (column c.counter B.rows)
  let tag := decodedOrdinal q v
  obtain ⟨hy,hyb⟩ := hrf.tag tag (decodedOrdinal q q) hrs
  have hEntry := decoded_link_entry hq c.counter r a v i base U.tape
  let N := tagged (decodedOrdinal q q) (originalReadCommand r a.address a.scratch)
  let M := ordinalDecoderCommand q hq c.counter
  have hX := hcf.chain_first M N ordinalPhysicalExit (decodedReadResume r a) (tagExit originalReadExit)
    inp 0 (hEntry.symm ▸ hy)
  obtain ⟨hB,_⟩ := hcf.chain_bounded M N ordinalPhysicalExit (decodedReadResume r a)
    inp 0 hcs (hEntry.symm ▸ hyb)
  refine ⟨xs++0::ys,V,?_,hX,hB,?_⟩
  · simp only [List.length_append,List.length_cons,Nat.add_mul] at hcl hrl ⊢
    omega
  · intro p h1 h2 h3 h4
    exact (hrF p h2 h3 h4).trans (hcF p h1)

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
