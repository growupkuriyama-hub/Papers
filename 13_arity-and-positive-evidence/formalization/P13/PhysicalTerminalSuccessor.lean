import P13.PhysicalPreparedSuccessor
import P13.PhysicalDispatchOutcomes

namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack

private theorem terminal_replay {C q n B : ℕ} (sel : Fin 6↪Fin C) (x : Fin n→Bool)
    (old : Bool) (inst : Instruction q) (h : inst=.accept ∨ inst=.reject)
    (I : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (hCap : b+1≤B) :
    let entry := postStart sel old inst I b t
    BoundedTrace (postBody sel (old,inst)) x B entry [] ∧
      FirstExit (postBody sel (old,inst)) x (postExit (old,inst)) entry [] entry := by
  refine ⟨.nil hCap,.done ?_⟩
  rcases h with h|h <;> subst inst <;> rfl

private theorem terminal_read {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {stop : Fin q→Bool} {s u : Config q n} {as : List (Fin c)}
    (h : FirstExit M x stop s as u) : read (TwoTrack.step M x) s as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem physical_terminal_successor {C q c n k B : ℕ} (sel : Fin 6↪Fin C) (zero addr scratch : Fin C)
    (M : Program q c) (x : Fin n→Bool) (a : Fin c) (s : Fin q) (I : Fin (n+2)) (J : Fin (k+1))
    (word : Fin (2^(k+1))) (b : ℕ) (t : ℕ→Symbol)
    {p : Config (ObservedDispatchSize C q) n} {as : List (Fin c)}
    (hCap : b+1≤B)
    (hS : BoundedTrace (observedDispatch zero addr scratch M s) x B p as)
    (hE : FirstExit (observedDispatch zero addr scratch M s) x observedDispatchExit p as
      (observedDispatchOutcome (M.action s (readInput x I) (word.val.testBit J.val) a)
        (word.val.testBit J.val) I b t))
    (h : M.action s (readInput x I) (word.val.testBit J.val) a=.accept ∨
         M.action s (readInput x I) (word.val.testBit J.val) a=.reject) :
    let old := word.val.testBit J.val
    let inst := M.action s (readInput x I) old a
    let D := compile (physicalSuccessor sel zero addr scratch M s)
    let start := encode (mapConfig leftPC p)
    let clock := expand (as++[a])
    let endpoint := physicalSuccessorEnd old inst (postStart sel old inst I b t)
    Within D x (2*B+1) start clock ∧
      read (unboundedStep D x) start clock=encode endpoint ∧
      packedOrdinalStep M x (activeRank s I J word) a=terminalRank inst := by
  let inst := M.action s (readInput x I) (word.val.testBit J.val) a
  let old := word.val.testBit J.val
  obtain ⟨hT,hTE⟩ := terminal_replay sel x old inst h I b t hCap
  obtain ⟨hAll,hAllE⟩ := successor_link_first sel zero addr scratch M s x a old inst I b t
    hS hE hT hTE
  refine ⟨hAll.expand,?_,?_⟩
  · exact (read_expand _ _ _ _).trans (congrArg encode (terminal_read hAllE))
  · have he : inputAddress (packedCodec q n k (activeRank s I J word))=I := by rw [activeRank_decode]; rfl
    rw [←rankTick_exact,he]
    rcases h with hA|hR
    · exact (rankTick_accept M (readInput x I) s I J word a hA).trans (by rw [hA]; rfl)
    · exact (rankTick_reject M (readInput x I) s I J word a hR).trans (by rw [hR]; rfl)

end P13.Diagnostics.Indexed.PhysicalAdapter
