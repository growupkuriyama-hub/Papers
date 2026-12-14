import P13.PhysicalObservedBankReturn
import P13.PhysicalQueryReturn

/-! Read the actual original-input symbol at a register address,
rewind to the left end, and return in the same work bank. The four
possible observations are carried in finite control, including both end
markers. This is not a graph-input or random-access oracle. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value symbolPC)

abbrev TaggedObservationWidth (C : ℕ) := LookupSize C+4*4

def taggedObservationTail : Source (4*4) 1 :=
  frameSource (fun (_ : Fin 4) => normalizeQueryHeads) (0 : Fin 4)

def taggedObservationResume {C : ℕ} (p : Fin (LookupSize C)) : Fin (4*4) :=
  framePC (lookupTag p) normalizeQueryHeads.initial

def taggedObservation {C : ℕ} (zero addr scratch : Fin C) : Source (TaggedObservationWidth C) 1 :=
  link (lookup zero addr scratch) taggedObservationTail lookupExit taggedObservationResume

def taggedObservationExit {C : ℕ} : Fin (TaggedObservationWidth C)→Bool :=
  secondExit (frameExit (fun _ => queryHeadsExit))

def taggedObservationPC {C : ℕ} (obs : InputSymbol) : Fin (TaggedObservationWidth C) :=
  rightPC (framePC (symbolPC obs) (rightPC (Fin.last 1)))

def taggedObservationTag {C : ℕ} (p : Fin (TaggedObservationWidth C)) : Fin 4 :=
  match finSumFinEquiv.symm p with
  | .inl _ => 0
  | .inr j => (finProdFinEquiv.symm j).1

@[simp] theorem tagged_observation_tag {C : ℕ} (obs : InputSymbol) :
    taggedObservationTag (taggedObservationPC (C:=C) obs)=symbolPC obs := by
  simp [taggedObservationTag,taggedObservationPC,rightPC,framePC]

private theorem tagged_lookup_resume {C N : ℕ} (obs : InputSymbol) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) :
    resumeConfig (taggedObservationResume (C:=C))
      (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (observed obs i b t)))) =
      mapConfig (framePC (symbolPC obs)) (mapConfig (leftPC (q:=2) (r:=2)) (Counter.rewindConfig 0 i b t)) := by
  simp [resumeConfig,taggedObservationResume,lookupTag,mapConfig,rightPC,observed,
    normalizeQueryHeads,Counter.rewindConfig]
  rfl

theorem tagged_observation_first {C N : ℕ} (zero addr scratch : Fin C) (hne : zero≠scratch)
    (x : Fin N→Bool) (goal i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (h0 : value (column zero ws)=0) (hAddr : value (column addr ws)=goal.val)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let cap := b+1+C*ws.length
    let Q := taggedObservation zero addr scratch
    let init := alignedAt Q.initial i (b+1) t
    ∃ u out as, as.length≤4*(C*ws.length)+i.val+11+(goal.val+1)*(4*(C*ws.length)+3)+goal.val ∧
      BoundedTrace Q x cap init as ∧
      FirstExit Q x taggedObservationExit init as
        (alignedAt (taggedObservationPC (readInput x goal)) 0 (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      ∀ p,p≠scratch → column p out=column p ws := by
  let cap := b+1+C*ws.length
  let Q := taggedObservation zero addr scratch
  let tag := symbolPC (readInput x goal)
  obtain ⟨as,u,out,hTimeA,hSpaceA,hExitA,hData,hLen,hKeep,hFrame⟩ :=
    lookup_first zero addr scratch hne x goal i b t ws h0 hAddr hL hRows hR
  obtain ⟨bs,hTimeB,hSpaceB,hExitB⟩ := query_heads_return x goal b u
    (cap:=cap) (by dsimp [cap]; omega)
  have hSpaceF := frameBounded (fun (_ : Fin 4) => normalizeQueryHeads) 0 tag x hSpaceB
  have hExitF := frameFirstExit (fun (_ : Fin 4) => normalizeQueryHeads) 0 tag x
    (fun _ => queryHeadsExit) hExitB
  have hRes := tagged_lookup_resume (C:=C) (readInput x goal) goal b u
  obtain ⟨hAllB,_⟩ := hExitA.chain_bounded (lookup zero addr scratch) taggedObservationTail lookupExit
    taggedObservationResume x (0 : Fin 1) hSpaceA (hRes.symm ▸ hSpaceF)
  have hAll := linked_first_exit (lookup zero addr scratch) taggedObservationTail lookupExit
    (frameExit (fun _ => queryHeadsExit)) taggedObservationResume x (0 : Fin 1)
    hExitA (hRes.symm ▸ hExitF)
  refine ⟨u,out,as++0::bs,?_,?_,?_,hData,hLen,(hFrame _ (.inl le_rfl)).trans hL,
    (hFrame _ (.inr (by omega))).trans hR,hKeep⟩
  · rw [List.length_append,List.length_cons,hTimeB]
    omega
  · exact hAllB
  · exact hAll

end P13.Diagnostics.Indexed.PhysicalAdapter
