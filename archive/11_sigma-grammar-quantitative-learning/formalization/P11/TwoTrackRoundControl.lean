import P11.TwoTrackRoundArithmetic

/-! Physical control for one descending outer round. Phase zero
decrements the queried ordinal; a borrow finishes the round.
Phases one and two verify the chosen false/true bit.
Only a returned true query can reach the increment phase. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.Round

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (value)
open Wide (column)

set_option maxRecDepth 4096

def queryBlock (f : Bool) : Block 2 2 where
  controls := roundCheckSize
  source := returnOnly (roundCheck f)
  returned p := if roundCheckExit p then some 0 else none

def siteBlock (p : Fin 4) : Block 2 2 :=
  if p=0 then arith decrementQuery else if p=3 then arith incrementRound else queryBlock (p=2)

abbrev size := Wide.size slots+roundCheckSize

theorem siteFits (p : Fin 4) : (siteBlock p).controls≤size := by
  unfold siteBlock
  split
  · exact Nat.le_add_right _ _
  · split
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _

def next (p : Fin 4) (f : Fin 2) (_ : InputSymbol) (_ : Symbol) (a : Fin 2) : Jump 4 :=
  if p=0 then
    if f=1 then .accept else .next (if a=0 then 1 else 2) .stay .right
  else .next (if p=2 then 3 else 0) .stay .right

def controller : Driver 4 size 2 2 := blocks siteBlock siteFits 0 next

def siteStart {n : ℕ} (p : Fin 4) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config size n := some (some ((controller.cmd p).initial,i,2*(b+1),t))

@[simp] theorem siteDown : siteBlock 0=arith decrementQuery := rfl
@[simp] theorem siteUp : siteBlock 3=arith incrementRound := rfl
@[simp] theorem siteFalse : siteBlock 1=queryBlock false := rfl
@[simp] theorem siteTrue : siteBlock 2=queryBlock true := rfl

theorem siteNoAccept (p : Fin 4) : NoAccept (controller.cmd p) := by
  have h : NoAccept (siteBlock p).source := by
    unfold siteBlock
    by_cases h0 : p=0
    · rw [if_pos h0]; exact return_only_no_accept _
    · rw [if_neg h0]
      by_cases h3 : p=3
      · rw [if_pos h3]; exact return_only_no_accept _
      · rw [if_neg h3]; exact return_only_no_accept _
  exact pad_preserves_no_accept _ _ h

def returning : Source (4*size+1) 2 := AcceptReturn.program (program controller)
def roundStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config (4*size+1) n :=
  mapConfig leftPC (mapConfig (pc (0 : Fin 4)) (siteStart 0 i b t))

def aluOut {n : ℕ} (p : Fin 4) (op : Wide.Command slots)
    (h : siteBlock p=arith op) (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config size n :=
  mapConfig (Fin.castLE (siteFits p))
    (h.symm ▸ (censusArithResult f i b t : Config (arith op).controls n))

def checkOut {n : ℕ} (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config size n :=
  if f then mapConfig (Fin.castLE (siteFits 2)) (roundCheckDone i b t)
  else mapConfig (Fin.castLE (siteFits 1)) (roundCheckDone i b t)

theorem down_dispatch {n : ℕ} (inp : Fin n → Bool) (f : Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    resume controller inp 0 (aluOut 0 decrementQuery siteDown f i b t) a =
      if f then .accept else .regular (if a=0 then 1 else 2) (siteStart (if a=0 then 1 else 2) i b t) := by
  have hp : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [controller,blocks,resume,aluOut,arith,arithmeticBlock,censusArithResult,
    Wide.active,mapConfig,flagLabel,next,move,moveNat,siteStart,hp]

theorem up_dispatch {n : ℕ} (inp : Fin n → Bool) (f : Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    resume controller inp 3 (aluOut 3 incrementRound siteUp f i b t) a=.regular 0 (siteStart 0 i b t) := by
  have hp : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [controller,blocks,resume,aluOut,arith,arithmeticBlock,censusArithResult,
    Wide.active,mapConfig,flagLabel,next,move,moveNat,siteStart,hp]

theorem check_dispatch {n : ℕ} (inp : Fin n → Bool) (f : Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    resume controller inp (if f then 2 else 1) (checkOut f i b t) a =
      .regular (if f then 3 else 0) (siteStart (if f then 3 else 0) i b t) := by
  have hp : 2*b+1+1=2*(b+1) := by omega
  cases f <;> simp [controller,blocks,resume,checkOut,queryBlock,roundCheckDone,roundCheckPC,
    roundCheckExit,AcceptReturn.exit,AcceptReturn.returnPC,finalExit,rightPC,mapConfig,
    flagLabel,next,move,moveNat,siteStart,hp]

private theorem invert_block {n k : ℕ} (inp : Fin n → Bool) (p : Fin 4)
    (x : Config (siteBlock p).controls n) {w : List (Fin 2)} {u : Config size n}
    (h : FirstExit (controller.cmd p) inp (controller.exit p) (mapConfig (Fin.castLE (siteFits p)) x) w u)
    (hs : BoundedTrace (controller.cmd p) inp k (mapConfig (Fin.castLE (siteFits p)) x) w) :
    ∃ y, u=mapConfig (Fin.castLE (siteFits p)) y ∧
      FirstExit (siteBlock p).source inp (siteBlock p).exit x w y ∧
      BoundedTrace (siteBlock p).source inp k x w := by
  have he : controller.exit p=padExit (siteBlock p).exit := by
    funext j
    exact pad_returned_isSome (siteBlock p).returned j
  rw [he] at h
  change FirstExit (pad (siteFits p) (siteBlock p).source) inp (padExit (siteBlock p).exit) _ _ _ at h
  obtain ⟨y,hu,hf⟩ := pad_first_inverse (siteFits p) (siteBlock p).source inp (siteBlock p).exit _ _ _ h
  change BoundedTrace (pad (siteFits p) (siteBlock p).source) inp k
    (mapConfig (Fin.castLE (siteFits p)) x) w at hs
  exact ⟨y,hu,hf,(pad_bounded_iff (siteFits p) _ _ _ _).mp hs⟩

theorem alu_replay {n N b W k : ℕ} (inp : Fin n → Bool)
    (p : Fin 4) (op : Wide.Command slots) (he : siteBlock p=arith op)
    (i : Fin (n+2)) (B : Bank N b W) (hz : ev zero≠op.dst) (hd : ev dim≠op.dst)
    (hk : 2*(b+1+C*W)≤k) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤4*(slots*W)+3 ∧
      FirstExit (controller.cmd p) inp (controller.exit p) (siteStart p i b B.tape) w
        (aluOut p op he (op.effect B.rows).1 i b V.tape) ∧
      BoundedTrace (controller.cmd p) inp k (siteStart p i b B.tape) w ∧
      V.rows=(op.effect B.rows).2 ∧ (∀ j, j≠op.dst → column j V.rows=column j B.rows) := by
  obtain ⟨w,V,hl,hf,hs,hr,hc⟩ := census_arithmetic_replay inp i B op hz hd
  have x := (return_only_first_exit_iff op.macro inp (Wide.exit (C:=slots)) _ _ _).mpr ⟨hf,hs.mono hk⟩
  have hLift (R : Block 2 2) (hR : R=arith op) :
      FirstExit R.source inp R.exit (some (some (R.source.initial,i,2*(b+1),B.tape))) w
        (hR.symm ▸ (censusArithResult (op.effect B.rows).1 i b V.tape : Config (arith op).controls n)) ∧
      BoundedTrace R.source inp k (some (some (R.source.initial,i,2*(b+1),B.tape))) w := by
    subst R
    exact ⟨(arithmeticBlock_exit op).symm ▸ x.1,x.2⟩
  obtain ⟨hf',hs'⟩ := (padded_block_returns (k:=k) siteBlock siteFits 0 p next inp _ _ w).mpr (hLift _ he)
  exact ⟨w,V,hl,hf',hs',hr,hc⟩

theorem alu_return_sound {n N b W k : ℕ} (inp : Fin n → Bool)
    (p : Fin 4) (op : Wide.Command slots) (he : siteBlock p=arith op)
    (i : Fin (n+2)) (B : Bank N b W) (hz : ev zero≠op.dst) (hd : ev dim≠op.dst)
    {w : List (Fin 2)} {u : Config size n}
    (h : FirstExit (controller.cmd p) inp (controller.exit p) (siteStart p i b B.tape) w u)
    (hs : BoundedTrace (controller.cmd p) inp k (siteStart p i b B.tape) w) :
    ∃ V : Bank N b W, u=aluOut p op he (op.effect B.rows).1 i b V.tape ∧
      V.rows=(op.effect B.rows).2 ∧ (∀ j, j≠op.dst → column j V.rows=column j B.rows) := by
  let x : Config (siteBlock p).controls n := some (some ((siteBlock p).source.initial,i,2*(b+1),B.tape))
  obtain ⟨y,hu,hf,hb⟩ := invert_block inp p x h hs
  have ht (R : Block 2 2) (hR : R=arith op) (x y : Config R.controls n)
      (hx : x=some (some (R.source.initial,i,2*(b+1),B.tape)))
      (hf : FirstExit R.source inp R.exit x w y) (hb : BoundedTrace R.source inp k x w) :
      ∃ V : Bank N b W,
        y=(hR.symm ▸ (censusArithResult (op.effect B.rows).1 i b V.tape : Config (arith op).controls n)) ∧
        V.rows=(op.effect B.rows).2 ∧ (∀ j, j≠op.dst → column j V.rows=column j B.rows) := by
    subst R x
    have hx : (arith op).exit=Wide.exit (C:=slots) := arithmeticBlock_exit op
    rw [hx] at hf
    have hh := (return_only_first_exit_iff op.macro inp (Wide.exit (C:=slots)) _ _ _).mp ⟨hf,hb⟩
    exact census_arithmetic_first_return inp i B op hz hd hh.1
  obtain ⟨V,hv,hr,hc⟩ := ht (siteBlock p) he x y rfl hf hb
  refine ⟨V,?_,hr,hc⟩
  rw [hu,hv]
  rfl

private theorem queryBlock_exit (f : Bool) : (queryBlock f).exit=roundCheckExit := by
  funext p
  cases h : roundCheckExit p <;> simp [Block.exit,queryBlock,h]

theorem check_return_sound {N b W : ℕ} (f : Bool) (A : Fin N → Fin N → Bool)
    (s z source query : Fin N) (depth : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=query.val)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source depth).card)
    {w : List (Fin 2)} {o : Config size (Wide.graphSize s z)}
    (h : FirstExit (controller.cmd (if f then 2 else 1)) (Wide.graphInput (Wide.graphArc A) s z)
      (controller.exit (if f then 2 else 1)) (siteStart (if f then 2 else 1) i b B.tape) w o)
    (hb : BoundedTrace (controller.cmd (if f then 2 else 1)) (Wide.graphInput (Wide.graphArc A) s z)
      (2*(b+1+C*W)+1) (siteStart (if f then 2 else 1) i b B.tape) w) :
    (f=true ↔ Walk (Wide.graphDelta A) query (depth+1) source) ∧
      ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
        o=checkOut f j b V.tape ∧ Protected B V := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  cases f
  · obtain ⟨y,ho,hf,hb'⟩ := invert_block inp 1 (roundCheckStart i b B.tape) h hb
    have he : (siteBlock 1).exit=roundCheckExit := queryBlock_exit false
    rw [he] at hf
    have hat := (return_only_first_exit_iff (roundCheck false) inp roundCheckExit _ _ _).mp ⟨hf,hb'⟩
    obtain ⟨hbit,j,V,rfl,hkeep⟩ := round_check_sound false A s z source query depth i B hcap hW hs hd hy hp hat.1 hat.2
    exact ⟨hbit,j,V,ho,hkeep⟩
  · obtain ⟨y,ho,hf,hb'⟩ := invert_block inp 2 (roundCheckStart i b B.tape) h hb
    have he : (siteBlock 2).exit=roundCheckExit := queryBlock_exit true
    rw [he] at hf
    have hat := (return_only_first_exit_iff (roundCheck true) inp roundCheckExit _ _ _).mp ⟨hf,hb'⟩
    obtain ⟨hbit,j,V,rfl,hkeep⟩ := round_check_sound true A s z source query depth i B hcap hW hs hd hy hp hat.1 hat.2
    exact ⟨hbit,j,V,ho,hkeep⟩

theorem check_return_complete {N b W : ℕ} (f : Bool) (A : Fin N → Fin N → Bool)
    (s z source query : Fin N) (depth : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=query.val)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source depth).card)
    (hbit : f=true ↔ Walk (Wide.graphDelta A) query (depth+1) source) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    let p := if f then (2 : Fin 4) else 1
    ∃ (w : List (Fin 2)) (o : Config size (Wide.graphSize s z)),
      FirstExit (controller.cmd p) inp (controller.exit p) (siteStart p i b B.tape) w o ∧
      BoundedTrace (controller.cmd p) inp (2*(b+1+C*W)+1) (siteStart p i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨w,y,hf,hb⟩ := round_check_complete f A s z source query depth i B hcap hW hs hd hy hp hbit
  have hh := (return_only_first_exit_iff (roundCheck f) inp roundCheckExit _ _ _).mpr ⟨hf,hb⟩
  cases f
  · have he : (siteBlock 1).exit=roundCheckExit := queryBlock_exit false
    obtain ⟨hf',hb'⟩ := (padded_block_returns (k:=2*(b+1+C*W)+1)
        siteBlock siteFits 0 1 next inp (roundCheckStart i b B.tape) y w).mpr
      ⟨by rw [he]; exact hh.1,hh.2⟩
    exact ⟨w,_,hf',hb'⟩
  · have he : (siteBlock 2).exit=roundCheckExit := queryBlock_exit true
    obtain ⟨hf',hb'⟩ := (padded_block_returns (k:=2*(b+1+C*W)+1)
        siteBlock siteFits 0 2 next inp (roundCheckStart i b B.tape) y w).mpr
      ⟨by rw [he]; exact hh.1,hh.2⟩
    exact ⟨w,_,hf',hb'⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.Round
