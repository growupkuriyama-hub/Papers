import P13.PhysicalCounting.WideWorkPatch
import P13.PhysicalWideHeads

/-! A chosen source instruction operates on a single wide bank.
The mask/word scratch and the saved head registers are disjoint,
so a physical bit update can be followed by real checked movements
in both directions. Both overruns are retained as return tags. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev WideNextActionSize {C : ℕ} (word : Fin 8↪Fin C) := (wideWorkPatch word false).control+WideHeadWidth C

def wideNextAction {C : ℕ} (word : Fin 8↪Fin C) (heads : Fin 6↪Fin C)
    (v : Bool) (di dj : Direction) : Source (WideNextActionSize word) 1 :=
  let A := wideWorkPatch word v
  let B := wideCheckedHeads heads di dj
  link A.code B A.stop (fun _ => B.initial)

def wideNextActionExit {C : ℕ} (word : Fin 8↪Fin C) : Fin (WideNextActionSize word)→Bool :=
  secondExit wideHeadsExit

def wideNextActionGood {C : ℕ} (word : Fin 8↪Fin C) : Fin (WideNextActionSize word)→Bool :=
  secondExit (secondExit (nodeExit headOK))

theorem wide_next_action_good {C N ni nj : ℕ} (word : Fin 8↪Fin C) (heads : Fin 6↪Fin C)
    (di dj : Direction) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (I : Fin ni) (J : Fin nj) :
    atExit (wideNextActionGood word) (mapConfig rightPC (wideHeadOutcome heads di dj i b t I J)) =
      ((move di I).isSome && (move dj J).isSome) := by
  rw [wideNextActionGood,exit_right_exact]
  cases he : move di I with
  | none =>
    simp only [wideHeadOutcome,he,Option.isSome_none,Bool.false_and]
    change atExit (secondExit (nodeExit headOK))
      (mapConfig leftPC (driveStart (wideFirstDriver heads di) 4 i (b+1) t))=false
    simp [atExit,secondExit,driveStart,mapConfig,leftPC,Wide.active]
  | some I' =>
    simp only [wideHeadOutcome,he,Option.isSome_some,Bool.true_and,exit_right_exact]
    change nodeExit headOK (drivePC (moveTag (move dj J)) _)=_
    rw [exit_at_node]
    cases hf : move dj J <;> simp [moveTag,headOK,headDone,hf]

structure WideNextActionOutput {C ni nj k : ℕ} (word : Fin 8↪Fin C) (heads : Fin 6↪Fin C)
    (v : Bool) (di dj : Direction) (I : Fin ni) (J : Fin nj) (K : Fin k) (w : Fin (2^k))
    (before after : List (Row C)) : Prop where
  outputWord : value (column (word 7) after)=(packedWrite w K v).val
  inputHead : ∀ I', move di I=some I' → value (column (heads 1) after)=I'.val
  workHead : match move di I with
    | none => column (heads 3) after=column (heads 3) before
    | some _ => ∀ J',move dj J=some J' → value (column (heads 3) after)=J'.val
  frame : ∀ p,p∉Set.range word → p≠heads 1 → p≠heads 3 → p≠heads 5 →
    column p after=column p before

theorem wide_next_action_first {C N k ni nj : ℕ} (word : Fin 8↪Fin C) (heads : Fin 6↪Fin C)
    (separate : Disjoint (Set.range word) (Set.range heads)) (v : Bool) (di dj : Direction)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (I : Fin ni) (J : Fin nj) (K : Fin k) (w : Fin (2^k))
    (hZ : value (column (word 0) ws)=0) (hK : value (column (word 1) ws)=K.val)
    (hM : value (column (word 2) ws)=1) (hQ : value (column (word 5) ws)=0)
    (hOne : value (column (word 6) ws)=1) (hCopy : column (word 3) ws=column (word 7) ws)
    (hWord : value (column (word 7) ws)=w.val) (hFit : k≤ws.length)
    (hhOne : value (column (heads 0) ws)=1) (hhI : value (column (heads 1) ws)=I.val)
    (hhNi : value (column (heads 2) ws)=ni) (hhJ : value (column (heads 3) ws)=J.val)
    (hhNj : value (column (heads 4) ws)=nj)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let A := wideNextAction word heads v di dj
    let initial := alignedAt A.initial i (b+1) t
    ∃ u out as, BoundedTrace A x (b+1+C*ws.length) initial as ∧
      FirstExit A x (wideNextActionExit word) initial as
        (mapConfig rightPC (wideHeadOutcome heads di dj i b u I J)) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+C*ws.length)=marker ∧
      WideNextActionOutput word heads v di dj I J K w ws out := by
  let A := wideWorkPatch word v
  let B := wideCheckedHeads heads di dj
  obtain ⟨tA,a,_,hA,hDataA,hLenA,hLA,hRA,hWordA,hKeepA⟩ :=
    wide_work_patch_first word x i b t ws w K v hZ hK hM hQ hOne hCopy hWord hFit hL hRows hR
  have hKeepHead (j : Fin 6) : column (heads j) a=column (heads j) ws :=
    hKeepA _ (fun he => Set.disjoint_left.mp separate he ⟨j,rfl⟩)
  obtain ⟨bs,u,out,_,hS,hE,hData,hLen,hI,hJ,hKeep,hFrame⟩ :=
    wide_checked_heads_trace heads di dj x i b tA a I J
      ((congrArg value (hKeepHead 0)).trans hhOne) ((congrArg value (hKeepHead 1)).trans hhI)
      ((congrArg value (hKeepHead 2)).trans hhNi) ((congrArg value (hKeepHead 3)).trans hhJ)
      ((congrArg value (hKeepHead 4)).trans hhNj) hLA hDataA (by rwa [hLenA])
  change (∀ p,p≤b ∨ b+C*a.length<p → u p=tA p) at hFrame
  rw [hLenA] at hS hFrame
  obtain ⟨pc,as,_,hAS,hAE⟩ := hA.trace
  have hMid : resumeConfig (fun (_ : Fin A.control) => B.initial) (alignedAt pc i (b+1) tA)=
      wideHeadsStart heads di i b tA := rfl
  have hExit := linked_first_exit A.code B A.stop wideHeadsExit (fun _ => B.initial)
    x (0 : Fin 1) hAE (hMid.symm ▸ hE)
  obtain ⟨hAll,_⟩ := hAE.chain_bounded A.code B A.stop (fun _ => B.initial)
    x (0 : Fin 1) hAS (hMid.symm ▸ hS)
  have hh (j : Fin 6) : word 7≠heads j := fun he =>
    Set.disjoint_left.mp separate ⟨7,rfl⟩ ⟨j,he.symm⟩
  refine ⟨u,out,as++0::bs,hAll,hExit,hData,hLen.trans hLenA,
    (hFrame _ (.inl le_rfl)).trans hLA,(hFrame _ (.inr (by omega))).trans hRA,
    ⟨(congrArg value (hKeep _ (hh 1) (hh 3) (hh 5))).trans hWordA,hI,?_,?_⟩⟩
  · cases he : move di I
    · exact (by simpa only [he] using hJ : column (heads 3) out=column (heads 3) a).trans (hKeepHead 3)
    · simpa only [he] using hJ
  · intro p hp h1 h3 h5
    exact (hKeep p h1 h3 h5).trans (hKeepA p hp)

end P13.Diagnostics.Indexed.PhysicalAdapter
