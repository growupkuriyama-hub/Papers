import P11.TwoTrackLayerGuard

/-! Iterate verified physical layer transitions through depth N-1.
The result is a reusable bank carrying the exact final layer count;
target testing and blank initialization are independent callers. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.LayerLoop

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (value)
open Wide (column)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def guardBlock : Block 2 2 where
  controls := layerGuardSize
  source := returnOnly layerGuard
  returned p := if layerGuardExit p then
    some (flagLabel (((finProdFinEquiv (m:=5) (n:=Wide.size slots)).symm p).1==3))
    else none

def layerBlock : Block 2 2 where
  controls := layerStepSize
  source := returnOnly layerStep
  returned p := if layerStepExit p then some 0 else none

def block (p : Fin 2) : Block 2 2 := if p=0 then guardBlock else layerBlock
abbrev size := layerGuardSize+layerStepSize

theorem fits (p : Fin 2) : (block p).controls≤size := by
  unfold block
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

def go (p : Fin 2) (f : Fin 2) (_ : InputSymbol) (_ : Symbol) (_ : Fin 2) : Jump 2 :=
  if p=0 then if f=1 then .accept else .next 1 .stay .stay else .next 0 .stay .stay

def controller : Driver 2 size 2 2 := blocks block fits 0 go

theorem no_accept (p : Fin 2) : NoAccept (controller.cmd p) := by
  apply pad_preserves_no_accept
  change NoAccept (block p).source
  unfold block
  by_cases h : p=0
  · rw [if_pos h]; exact return_only_no_accept _
  · rw [if_neg h]; exact return_only_no_accept _

def start {n : ℕ} (p : Fin 2) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config size n :=
  some (some ((controller.cmd p).initial,i,2*(b+1),t))

def returning : Source (2*size+1) 2 := AcceptReturn.program (program controller)
def loopStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config (2*size+1) n :=
  mapConfig leftPC (mapConfig (pc (0 : Fin 2)) (start 0 i b t))
def loopDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config (2*size+1) n :=
  some (some (AcceptReturn.returnPC,i,2*(b+1),t))

def guardOut {n : ℕ} (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config size n :=
  mapConfig (Fin.castLE (fits 0)) (guardEnd f i b t)
def layerOut {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config size n :=
  mapConfig (Fin.castLE (fits 1)) (layerStepDone i b t)

private theorem guard_label (f : Bool) (c : Fin (Wide.size slots)) :
    guardBlock.returned (Wide.drivePC (if f then (3 : Fin 5) else 4) c)=some (flagLabel f) := by
  simp only [guardBlock,layerGuardExit,Wide.exit_at_node]
  simp only [Wide.drivePC,Equiv.symm_apply_apply]
  cases f <;> rfl

theorem guard_next {n : ℕ} (inp : Fin n → Bool) (f : Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    resume controller inp 0 (guardOut f i b t) a =
      if f then .accept else .regular 1 (start 1 i b t) := by
  simp only [guardOut,guardEnd,controller,blocks,resume,Wide.driveStart,Wide.active,mapConfig,pad_returned]
  have he (c : Fin (Wide.size slots)) :
      (block 0).returned (Wide.drivePC (if f then (3 : Fin 5) else 4) c)=some (flagLabel f) :=
    guard_label f c
  rw [he]
  cases f <;> simp [go,flagLabel,move,moveNat,start,controller,blocks]

theorem layer_next {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    resume controller inp 1 (layerOut i b t) a=.regular 0 (start 0 i b t) := by
  simp [layerOut,layerStepDone,layerStepExit,commitOddExit,layerExit,layerBankExit,layerDone,
    controller,block,blocks,resume,layerBlock,finalExit,Wide.driveStart,Wide.exit_at_node,
    Wide.active,mapConfig,rightPC,go,move,moveNat,start]

private theorem invert_block {n k : ℕ} (inp : Fin n → Bool) (p : Fin 2)
    (x : Config (block p).controls n) {w : List (Fin 2)} {u : Config size n}
    (h : FirstExit (controller.cmd p) inp (controller.exit p) (mapConfig (Fin.castLE (fits p)) x) w u)
    (hs : BoundedTrace (controller.cmd p) inp k (mapConfig (Fin.castLE (fits p)) x) w) :
    ∃ y, u=mapConfig (Fin.castLE (fits p)) y ∧
      FirstExit (block p).source inp (block p).exit x w y ∧ BoundedTrace (block p).source inp k x w := by
  have he : controller.exit p=padExit (block p).exit := by
    funext j
    exact pad_returned_isSome (block p).returned j
  rw [he] at h
  change FirstExit (pad (fits p) (block p).source) inp (padExit (block p).exit) _ _ _ at h
  obtain ⟨y,hu,hf⟩ := pad_first_inverse (fits p) (block p).source inp (block p).exit _ _ _ h
  change BoundedTrace (pad (fits p) (block p).source) inp k (mapConfig (Fin.castLE (fits p)) x) w at hs
  exact ⟨y,hu,hf,(pad_bounded_iff (fits p) _ _ _ _).mp hs⟩

private theorem guard_exit : (block 0).exit=layerGuardExit := by
  change guardBlock.exit=layerGuardExit
  funext p
  cases h : layerGuardExit p <;> simp [Block.exit,guardBlock,h]

private theorem layer_exit : (block 1).exit=layerStepExit := by
  change layerBlock.exit=layerStepExit
  funext p
  cases h : layerStepExit p <;> simp [Block.exit,layerBlock,h]

private theorem guard_site_sound {n N b W k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (hN : 0<N)
    {w : List (Fin 2)} {o : Config size n}
    (h : FirstExit (controller.cmd 0) inp (controller.exit 0) (start 0 i b B.tape) w o)
    (hb : BoundedTrace (controller.cmd 0) inp k (start 0 i b B.tape) w) :
    ∃ V : Bank N b W, o=guardOut (guardFlag B.rows) i b V.tape ∧
      (guardFlag B.rows=true ↔ value (column depthSlot B.rows)=N-1) ∧
      (∀ p, p≠indexSlot → column p V.rows=column p B.rows) := by
  obtain ⟨y,rfl,hf,hs⟩ := invert_block inp 0 (guardStart i b B.tape) h hb
  rw [guard_exit] at hf
  have x := (return_only_first_exit_iff layerGuard inp layerGuardExit _ _ _).mp ⟨hf,hs⟩
  obtain ⟨V,rfl,he,hc⟩ := guard_first_return inp i B hN x.1
  exact ⟨V,rfl,he,hc⟩

private theorem guard_site_complete {n N b W k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (hN : 0<N) (hk : 2*(b+1+C*W)≤k) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      FirstExit (controller.cmd 0) inp (controller.exit 0) (start 0 i b B.tape) w
        (guardOut (guardFlag B.rows) i b V.tape) ∧
      BoundedTrace (controller.cmd 0) inp k (start 0 i b B.tape) w ∧
      (guardFlag B.rows=true ↔ value (column depthSlot B.rows)=N-1) ∧
      (∀ p, p≠indexSlot → column p V.rows=column p B.rows) := by
  obtain ⟨w,V,_,hf,hs,hbit,hc⟩ := guard_replay inp i B hN
  have hh := (return_only_first_exit_iff layerGuard inp layerGuardExit _ _ _).mpr ⟨hf,hs.mono hk⟩
  obtain ⟨hf',hs'⟩ := (padded_block_returns (k:=k) block fits 0 0 go inp _ _ w).mpr
    ⟨by rw [guard_exit]; exact hh.1,hh.2⟩
  exact ⟨w,V,hf',hs',hbit,hc⟩

private theorem layer_site_sound {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W) (hfit : d+1<2^W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card)
    {w : List (Fin 2)} {o : Config size (Wide.graphSize s z)}
    (h : FirstExit (controller.cmd 1) (Wide.graphInput (Wide.graphArc A) s z) (controller.exit 1)
      (start 1 i b B.tape) w o)
    (hb : BoundedTrace (controller.cmd 1) (Wide.graphInput (Wide.graphArc A) s z) (2*(b+1+C*W)+1)
      (start 1 i b B.tape) w) :
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W), o=layerOut j b V.tape ∧
      value (column sourceSlot V.rows)=source.val ∧ value (column depthSlot V.rows)=d+1 ∧
      value (column priorSlot V.rows)=(layer (Wide.graphDelta A) source (d+1)).card := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨y,rfl,hf,ht⟩ := invert_block inp 1 (layerStepStart i b B.tape) h hb
  rw [layer_exit] at hf
  have hh := (return_only_first_exit_iff layerStep inp layerStepExit _ _ _).mp ⟨hf,ht⟩
  obtain ⟨j,V,rfl,hVs,hVd,hVp⟩ := layer_step_sound A s z source d i B hcap hW hfit hs hd hp hh.1 hh.2
  exact ⟨j,V,rfl,hVs,hVd,hVp⟩

private theorem layer_site_complete {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (p : Config size (Wide.graphSize s z)),
      FirstExit (controller.cmd 1) inp (controller.exit 1) (start 1 i b B.tape) w p ∧
      BoundedTrace (controller.cmd 1) inp (2*(b+1+C*W)+1) (start 1 i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨w,y,hf,hb⟩ := layer_step_complete A s z source d i B hcap hW hs hd hp
  have hh := (return_only_first_exit_iff layerStep inp layerStepExit _ _ _).mpr ⟨hf,hb⟩
  obtain ⟨hf',hb'⟩ := (padded_block_returns (k:=2*(b+1+C*W)+1) block fits 0 1 go inp _ _ w).mpr
    ⟨by rw [layer_exit]; exact hh.1,hh.2⟩
  exact ⟨w,_,hf',hb'⟩

/-- A physical loop return has reached exactly depth N-1 with
the exact cardinality there. There is no accepting bypass of
an intermediate guard or layer transition. -/
theorem loop_sound {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W) (hdmax : d≤N-1)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card)
    {w : List (Fin 2)} {y : Config (2*size+1) (Wide.graphSize s z)}
    (h : FirstExit returning (Wide.graphInput (Wide.graphArc A) s z) AcceptReturn.exit (loopStart i b B.tape) w y)
    (hb : BoundedTrace returning (Wide.graphInput (Wide.graphArc A) s z) (2*(b+1+C*W)+1)
      (loopStart i b B.tape) w) :
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W), y=loopDone j b V.tape ∧
      value (column sourceSlot V.rows)=source.val ∧ value (column depthSlot V.rows)=N-1 ∧
      value (column priorSlot V.rows)=(layer (Wide.graphDelta A) source (N-1)).card := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let k := 2*(b+1+C*W)+1
  have hN : 0<N := Nat.zero_lt_of_lt source.isLt
  have hsize : N≤Wide.graphSize s z := by unfold Wide.graphSize Wide.graphPrefix; omega
  obtain ⟨u,hR,rfl⟩ :=
    (returned_boundary_iff (k:=k) controller inp no_accept 0 (start 0 i b B.tape) (by simp [start]) y).mp ⟨w,h,hb⟩
  let I := fun (p : Fin 2) (x : Config size (Wide.graphSize s z)) =>
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W) (d' : ℕ),
      x=start p j b V.tape ∧ d'≤N-1 ∧ (p=1 → d'<N-1) ∧
      value (column sourceSlot V.rows)=source.val ∧ value (column depthSlot V.rows)=d' ∧
      value (column priorSlot V.rows)=(layer (Wide.graphDelta A) source d').card
  let O := fun x : Config (2*size) (Wide.graphSize s z) =>
    ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W), AcceptReturn.saved x=loopDone j b V.tape ∧
      value (column sourceSlot V.rows)=source.val ∧ value (column depthSlot V.rows)=N-1 ∧
      value (column priorSlot V.rows)=(layer (Wide.graphDelta A) source (N-1)).card
  have init : I 0 (start 0 i b B.tape) :=
    ⟨i,B,d,rfl,hdmax,fun e => ((by decide : (0 : Fin 2)≠1) e).elim,hs,hd,hp⟩
  apply hR.invariant (I:=I) (O:=O) _ _ init
  · intro p x t v a p' x' hi h₁ h₂ hres
    obtain ⟨j,V,d',rfl,hVmax,hVlt,hVs,hVd,hVp⟩ := hi
    fin_cases p
    · obtain ⟨D,he,hbit,hcols⟩ := guard_site_sound inp j V hN h₁ h₂
      change resume controller inp 0 t a=_ at hres
      rw [he,guard_next] at hres
      by_cases hflag : guardFlag V.rows=true
      · rw [if_pos hflag] at hres
        contradiction
      · rw [if_neg hflag] at hres
        injection hres with hp' hx'
        subst p'
        have hlt : d'<N-1 := by
          have hne : d'≠N-1 := fun hh => hflag (hbit.mpr (hVd.trans hh))
          omega
        exact ⟨j,D,d',hx'.symm,hVmax,fun _ => hlt,
          (congrArg value (hcols sourceSlot (by decide))).trans hVs,
          (congrArg value (hcols depthSlot (by decide))).trans hVd,
          (congrArg value (hcols priorSlot (by decide))).trans hVp⟩
    · have hlt := hVlt rfl
      have hfit : d'+1<2^W := by omega
      obtain ⟨j',D,he,hDs,hDd,hDp⟩ :=
        layer_site_sound A s z source d' j V hcap hW hfit hVs hVd hVp h₁ h₂
      change resume controller inp 1 t a=_ at hres
      rw [he,layer_next] at hres
      injection hres with hp' hx'
      subst p'
      exact ⟨j',D,d'+1,hx'.symm,by omega,fun e => ((by decide : (0 : Fin 2)≠1) e).elim,hDs,hDd,hDp⟩
  · intro p x t v a hi h₁ h₂ hres
    obtain ⟨j,V,d',rfl,hVmax,hVlt,hVs,hVd,hVp⟩ := hi
    fin_cases p
    · obtain ⟨D,he,hbit,hcols⟩ := guard_site_sound inp j V hN h₁ h₂
      change resume controller inp 0 t a=_ at hres
      rw [he,guard_next] at hres
      by_cases hflag : guardFlag V.rows=true
      · have hdn : d'=N-1 := hVd.symm.trans (hbit.mp hflag)
        refine ⟨j,D,by rw [he]; rfl,?_,?_,?_⟩
        · exact (congrArg value (hcols sourceSlot (by decide))).trans hVs
        · exact (congrArg value (hcols depthSlot (by decide))).trans (hbit.mp hflag)
        · exact (congrArg value (hcols priorSlot (by decide))).trans (by rwa [hdn] at hVp)
      · rw [if_neg hflag] at hres
        contradiction
    · have hlt := hVlt rfl
      have hfit : d'+1<2^W := by omega
      obtain ⟨j',D,he,_,_,_⟩ :=
        layer_site_sound A s z source d' j V hcap hW hfit hVs hVd hVp h₁ h₂
      change resume controller inp 1 t a=_ at hres
      rw [he,layer_next] at hres
      contradiction

private theorem loop_has_boundary {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d m : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W) (hrem : d+m=N-1)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ u, BoundaryRun controller inp (2*(b+1+C*W)+1) 0 (start 0 i b B.tape) u := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let k := 2*(b+1+C*W)+1
  have hN : 0<N := Nat.zero_lt_of_lt source.isLt
  have hsize : N≤Wide.graphSize s z := by unfold Wide.graphSize Wide.graphPrefix; omega
  change ∃ u, BoundaryRun controller inp k 0 (start 0 i b B.tape) u
  induction m generalizing d i B with
  | zero =>
    obtain ⟨w,V,h₁,h₂,hbit,_⟩ := guard_site_complete (k:=k) inp i B hN (by dsimp [k]; omega)
    have hf : guardFlag B.rows=true := hbit.mpr (hd.trans (by omega))
    rw [hf] at h₁
    exact ⟨_,.final h₁ h₂ (guard_next inp true i b V.tape 0)⟩
  | succ m ih =>
    obtain ⟨w,V,h₁,h₂,hbit,hcols⟩ := guard_site_complete (k:=k) inp i B hN (by dsimp [k]; omega)
    have hf : guardFlag B.rows=false := by
      have hn : guardFlag B.rows≠true := fun h => by have hh := hbit.mp h; omega
      simpa using hn
    rw [hf] at h₁
    have hVs := (congrArg value (hcols sourceSlot (by decide))).trans hs
    have hVd := (congrArg value (hcols depthSlot (by decide))).trans hd
    have hVp := (congrArg value (hcols priorSlot (by decide))).trans hp
    obtain ⟨v,t,h₃,h₄⟩ := layer_site_complete A s z source d i V hcap hW hVs hVd hVp
    obtain ⟨j,D,rfl,hDs,hDd,hDp⟩ :=
      layer_site_sound A s z source d i V hcap hW (by omega) hVs hVd hVp h₃ h₄
    obtain ⟨u,hn⟩ := ih (d+1) j D (by omega) hDs hDd hDp
    exact ⟨u,.next h₁ h₂ (guard_next inp false i b V.tape 0) (.next h₃ h₄ (layer_next inp j b D.tape 0) hn)⟩

theorem loop_complete {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source : Fin N) (d : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W) (hdmax : d≤N-1)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=d)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source d).card) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (y : Config (2*size+1) (Wide.graphSize s z)),
      FirstExit returning inp AcceptReturn.exit (loopStart i b B.tape) w y ∧
      BoundedTrace returning inp (2*(b+1+C*W)+1) (loopStart i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨u,h⟩ := loop_has_boundary A s z source d (N-1-d) i B hcap hW (by omega) hs hd hp
  obtain ⟨w,hf,hb⟩ := (returned_boundary_iff controller inp no_accept 0
    (start 0 i b B.tape) (by simp [start]) (AcceptReturn.saved u)).mpr ⟨u,h,rfl⟩
  exact ⟨w,_,hf,hb⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.LayerLoop
