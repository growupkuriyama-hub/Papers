import P13.PhysicalTargetFields
import P13.PhysicalInitHandoff
import P13.PhysicalControlFrames

/-! Compare both recorded heads against two target registers.
The caller's work tape is unchanged and the first equality flag
is kept while evaluating the second. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev CompareTailSize (C : ℕ) := 2+Wide.size C
abbrev HeadEqualSize (C : ℕ) := Wide.size C+2*CompareTailSize C

def compareTail {C : ℕ} (a b : Fin C) : Source (CompareTailSize C) 1 :=
  link (fixedAdvance 1) (program .compare a b false) advanceExit
    (fun _ => (program (c:=1) .compare a b false).initial)

def compareResume {C : ℕ} (a b : Fin C) (p : Fin (Wide.size C)) :
    Fin (2*CompareTailSize C) :=
  let f := (doneFlag p).getD true
  framePC (finTwoEquiv.symm f) (compareTail a b).initial

def compareHeadPair {C : ℕ} (i I j J : Fin C) : Source (HeadEqualSize C) 1 :=
  link (program .compare i I false) (frameSource (fun _ => compareTail j J) (0 : Fin 2))
    exit (compareResume j J)

def compareHeadExit {C : ℕ} : Fin (HeadEqualSize C)→Bool :=
  secondExit (frameExit (fun _ => secondExit exit))

def compareHeadOutcome {C n : ℕ} (a b : Bool) (i : Fin (n+2)) (base : ℕ) (t : ℕ→Symbol) :
    Config (HeadEqualSize C) n :=
  mapConfig rightPC (mapConfig (framePC (finTwoEquiv.symm a))
    (mapConfig rightPC (active (done b) i base t)))

def compareHeadFlag {C : ℕ} (p : Fin (HeadEqualSize C)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => true
  | .inr z =>
    let (f,k) := (finProdFinEquiv (m:=2) (n:=CompareTailSize C)).symm z
    finTwoEquiv f ||
    match finSumFinEquiv.symm k with
    | .inl _ => true
    | .inr p => (doneFlag p).getD true

theorem compare_head_flag_exact {C : ℕ} (a b : Bool) :
    compareHeadFlag (C:=C) (rightPC (framePC (finTwoEquiv.symm a)
      (rightPC ((Wide.codec C).symm (done b)))))=(a || b) := by
  simp [compareHeadFlag,rightPC,framePC]

theorem compare_head_first {C n : ℕ} (I I' J J' : Fin C) (x : Fin n→Bool)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t base=marker) (hw : Rows t (base+1) ws) (hr : t (base+1+C*ws.length)=marker) :
    let cap := base+1+C*ws.length
    let f := decide (value (column I ws)≠value (column I' ws))
    let g := decide (value (column J ws)≠value (column J' ws))
    let start := mapConfig leftPC (active (ready I false) i (base+1) t)
    ∃ (as : List (Fin 1)), as.length≤2*(4*(C*ws.length)+2)+3 ∧
      BoundedTrace (compareHeadPair I I' J J') x cap start as ∧
      FirstExit (compareHeadPair I I' J J') x compareHeadExit start as
        (compareHeadOutcome f g i base t) := by
  let cap := base+1+C*ws.length
  let f := decide (value (column I ws)≠value (column I' ws))
  let g := decide (value (column J ws)≠value (column J' ws))
  obtain ⟨as,hA,hAS,hAE⟩ := register_equal_first I I' x i base t ws hl hw hr
  obtain ⟨bs,hB,hBS,hBE⟩ := register_equal_first J J' x i base t ws hl hw hr
  obtain ⟨hMove,hMoveS⟩ := fixed_advance_replay x i base 1 t (0 : Fin 2) rfl
  let up := fun (_ : Fin 2) => (program (c:=1) .compare J J' false).initial
  have hUp : resumeConfig up (advanceAt (Fin.last 1) i (base+1) t)=
      active (ready J false) i (base+1) t := rfl
  obtain ⟨hEnd,_⟩ := hMove.chain_bounded (fixedAdvance 1) (program .compare J J' false)
    advanceExit up x (0 : Fin 1) (hMoveS.mono (l:=cap) (by dsimp [cap]; omega)) (hUp.symm ▸ hBS)
  have hFirst := linked_first_exit (fixedAdvance 1) (program .compare J J' false) advanceExit exit up
    x (0 : Fin 1) hMove (hUp.symm ▸ hBE)
  let flag := finTwoEquiv.symm f
  have hFrame := frameBounded (fun _ : Fin 2 => compareTail J J') (0 : Fin 2) flag x hEnd
  have hFrameE := frameFirstExit (fun _ : Fin 2 => compareTail J J') (0 : Fin 2) flag x
    (fun _ => secondExit exit) hFirst
  have hRet : resumeConfig (compareResume J J') (active (done f) i base t)=
      mapConfig (framePC flag) (mapConfig leftPC (advanceAt 0 i base t)) := by
    simp only [resumeConfig,mapConfig,compareResume,Wide.active,flag_done,Option.getD_some]
    rfl
  obtain ⟨hTotal,_⟩ := hAE.chain_bounded (program .compare I I' false)
    (frameSource (fun _ : Fin 2 => compareTail J J') 0) exit (compareResume J J') x (0 : Fin 1)
    hAS (hRet.symm ▸ hFrame)
  have hExact := linked_first_exit (program .compare I I' false)
    (frameSource (fun _ : Fin 2 => compareTail J J') 0) exit (frameExit (fun _ => secondExit exit))
    (compareResume J J') x (0 : Fin 1) hAE (hRet.symm ▸ hFrameE)
  refine ⟨as++0::(0::0::bs),?_,hTotal,hExact⟩
  simp only [List.length_append,List.length_cons]
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
