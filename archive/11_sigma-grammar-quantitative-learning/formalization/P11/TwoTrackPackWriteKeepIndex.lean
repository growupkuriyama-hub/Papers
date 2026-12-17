import P11.TwoTrackRegisterConstant
import P11.TwoTrackFirstExitLink

/-! A packed write whose mask uses a copied address. The actual
source head position is unchanged, so the subsequent checked
head move uses the correct pre-write address. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open Counter (value)
open Wide (column)

structure StableAddress (r : AddressedPatch) where
  original : Fin slots
  separate : ∀ p, original≠r.patch.col p

abbrev stablePatchSize := 2*Wide.size slots+addressedPatchSize

def stablePatchCommand (r : AddressedPatch) (s : StableAddress r) (b : Bool) :
    Source stablePatchSize 2 :=
  let next := addressedPatchCommand r b
  link (copyAddressCommand s.original r.patch.index) next
    (Wide.nodeExit copyAddressExit) (fun _ => next.initial)

def stablePatchExit : Fin stablePatchSize → Bool := rightExit addressedPatchExit

def stablePatchStart {n : ℕ} (r : AddressedPatch) (s : StableAddress r)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) : Config stablePatchSize n :=
  mapConfig leftPC (copyAddressForm s.original r.patch.index 0 i base t)

def stablePatchDone {n : ℕ} (r : AddressedPatch) (b : Bool)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) : Config stablePatchSize n :=
  mapConfig rightPC (addressedPatchDone r b i base t)

theorem stable_patch_replay {n N base W k : ℕ} (r : AddressedPatch) (s : StableAddress r)
    (b : Bool) (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W)
    (x : Fin (2^k)) (j : Fin k) (hW : k≤W)
    (hOld : value (column s.original B.rows)=j.val)
    (hWidth : value (column r.width B.rows)=W-1)
    (hWord : value (column r.patch.target B.rows)=x.val) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤(2*W+9)*(4*(slots*W)+3)+1 ∧
      FirstExit (stablePatchCommand r s b) inp stablePatchExit
        (stablePatchStart r s i base B.tape) w (stablePatchDone r b i base V.tape) ∧
      BoundedTrace (stablePatchCommand r s b) inp (2*(base+1+C*W))
        (stablePatchStart r s i base B.tape) w ∧
      value (column r.patch.target V.rows)=(packedWrite x j b).val ∧
      ∀ p, (∀ d, p≠r.patch.col d) → column p V.rows=column p B.rows := by
  obtain ⟨us,U,hl,hu,hbu,hj,hFrame⟩ := copy_address_replay s.original r.patch.index
    (r.patch.notZero _) (r.patch.notDim _) inp i B
  obtain ⟨vs,V,hm,hv,hbv,hValue,hKeep⟩ := addressed_patch_replay r b inp i U x j hW
    (by rwa [hj]) (by rwa [hFrame _ (r.widthAway _)]) (by rwa [hFrame _ (r.patch.apart (by decide))])
  let M := copyAddressCommand s.original r.patch.index
  let N := addressedPatchCommand r b
  let out := Wide.nodeExit (C:=slots) copyAddressExit
  let resume : Fin (2*Wide.size slots) → Fin addressedPatchSize := fun _ => N.initial
  have hEntry : resumeConfig resume (copyAddressForm s.original r.patch.index 1 i base U.tape)
      =addressedPatchStart r b i base U.tape := rfl
  have he := hu.chain_first M N out resume addressedPatchExit inp 0 (hEntry.symm ▸ hv)
  obtain ⟨hb,_⟩ := hu.chain_bounded M N out resume inp 0 hbu (hEntry.symm ▸ hbv)
  refine ⟨us++0::vs,V,?_,he,hb,hValue,?_⟩
  · simp only [List.length_append,List.length_cons,Nat.add_mul] at hl hm ⊢
    omega
  · intro p hp
    exact (hKeep p (hp _) (hp _) (hp _) (hp _) (hp _)).trans (hFrame p (hp _))

theorem stable_patch_first_return {n N base W k : ℕ} (r : AddressedPatch) (s : StableAddress r)
    (b : Bool) (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W)
    (x : Fin (2^k)) (j : Fin k) (hW : k≤W)
    (hOld : value (column s.original B.rows)=j.val)
    (hWidth : value (column r.width B.rows)=W-1)
    (hWord : value (column r.patch.target B.rows)=x.val)
    {w : List (Fin 2)} {p : Config stablePatchSize n}
    (h : FirstExit (stablePatchCommand r s b) inp stablePatchExit
      (stablePatchStart r s i base B.tape) w p) :
    ∃ V : Bank N base W, p=stablePatchDone r b i base V.tape ∧
      value (column r.patch.target V.rows)=(packedWrite x j b).val ∧
      value (column s.original V.rows)=j.val ∧
      ∀ p, (∀ d, p≠r.patch.col d) → column p V.rows=column p B.rows := by
  obtain ⟨_,V,_,he,_,hV,hKeep⟩ := stable_patch_replay r s b inp i B x j hW hOld hWidth hWord
  have hBlind := link_action_blind (copyAddressCommand s.original r.patch.index)
    (addressedPatchCommand r b) (Wide.nodeExit copyAddressExit)
    (fun _ => (addressedPatchCommand r b).initial) (by intros; rfl) (by intros; rfl)
  exact ⟨V,h.same_result (step_blind_of_action _ inp hBlind) he,
    hV,by rwa [hKeep _ s.separate],hKeep⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
