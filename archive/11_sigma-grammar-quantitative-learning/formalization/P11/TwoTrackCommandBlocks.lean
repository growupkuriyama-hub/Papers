import P11.TwoTrackCommandPad
import P11.TwoTrackVertexReturn
import P11.TwoTrackGraphCall

/-! The three reusable physical building blocks of the indexed walk:
choose a bounded vertex, copy/compare registers, and read an edge.
Each block publishes an exact return label, never a host-level
indexed access. Differently sized block tables are padded uniformly. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop

open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

structure Block (c F : ℕ) where
  controls : ℕ
  source : Source controls c
  returned : Fin controls → Option (Fin F)

def Block.exit {c F : ℕ} (B : Block c F) (p : Fin B.controls) : Bool :=
  (B.returned p).isSome

def padReturned {q Q F : ℕ} (r : Fin q → Option (Fin F)) (p : Fin Q) : Option (Fin F) :=
  if h : p.val<q then r ⟨p.val,h⟩ else none

@[simp] theorem pad_returned {q Q F : ℕ} (h : q≤Q) (r : Fin q → Option (Fin F)) (p : Fin q) :
    padReturned r (p.castLE h)=r p := by simp [padReturned,p.isLt]

@[simp] theorem pad_returned_isSome {q Q F : ℕ} (r : Fin q → Option (Fin F)) (p : Fin Q) :
    (padReturned r p).isSome=padExit (fun q => (r q).isSome) p := by
  by_cases h : p.val<q <;> simp [padReturned,padExit,h]

def blocks {K Q c F : ℕ} (B : Fin K → Block c F) (fits : ∀ p, (B p).controls≤Q)
    (entry : Fin K) (branch : Fin K → Fin F → InputSymbol → Symbol → Fin c → Jump K) :
    Driver K Q F c where
  cmd p := pad (fits p) (B p).source
  entry := entry
  returned p := padReturned (B p).returned
  branch := branch

theorem padded_block_returns {K Q c F n k : ℕ} (B : Fin K → Block c F)
    (fits : ∀ p, (B p).controls≤Q) (entry p : Fin K)
    (branch : Fin K → Fin F → InputSymbol → Symbol → Fin c → Jump K) (input : Fin n → Bool)
    (s t : Config (B p).controls n) (w : List (Fin c)) :
    let D := blocks B fits entry branch
    (FirstExit (D.cmd p) input (D.exit p) (mapConfig (Fin.castLE (fits p)) s) w
        (mapConfig (Fin.castLE (fits p)) t) ∧
      BoundedTrace (D.cmd p) input k (mapConfig (Fin.castLE (fits p)) s) w) ↔
    (FirstExit (B p).source input (B p).exit s w t ∧
      BoundedTrace (B p).source input k s w) := by
  have hx : (blocks B fits entry branch).exit p=padExit (B p).exit := by
    funext q
    exact pad_returned_isSome (B p).returned q
  dsimp only
  rw [hx]
  constructor
  · rintro ⟨hf,hs⟩
    obtain ⟨u,he,hu⟩ := pad_first_inverse (fits p) (B p).source input (B p).exit _ _ _ hf
    have hi : Function.Injective (mapConfig (Fin.castLE (fits p)) (n:=n)) := by
      intro a b h
      rcases a with (_ | (_ | ⟨s,i,j,t⟩)) <;> rcases b with (_ | (_ | ⟨v,x,y,u⟩)) <;>
        simp [mapConfig] at h ⊢
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h
      exact ⟨Fin.ext (congrArg Fin.val h₁),h₂,h₃,h₄⟩
    have htu := hi he
    exact ⟨htu.symm ▸ hu,(pad_bounded_iff (fits p) (B p).source input _ _).mp hs⟩
  · rintro ⟨hf,hs⟩
    exact ⟨pad_first (fits p) (B p).source input (B p).exit hf,
      (pad_bounded_iff (fits p) (B p).source input _ _).mpr hs⟩

def flagLabel (b : Bool) : Fin 2 := if b then 1 else 0

@[simp] theorem flagLabel_eq (b : Bool) : flagLabel b=1 ↔ b=true := by cases b <;> decide

def selectBlock {C : ℕ} (sz dst tmp : Fin C) : Block 2 2 where
  controls := Guess.selectSize C
  source := Guess.selectProgram sz dst tmp
  returned p := if Guess.selectExit (C:=C) p then some (flagLabel (Guess.selectFlag (C:=C) p)) else none

def arithmeticBlock {C : ℕ} (op : Wide.Command C) : Block 2 2 where
  controls := Wide.size C
  source := op.macro
  returned p := (Wide.doneFlag (C:=C) p).map flagLabel

def graphBlock {C : ℕ} (zero counter dim acc : Fin C) : Block 2 2 where
  controls := Wide.graphLookupSize C
  source := singleChoice (Wide.graphLookup zero counter dim acc) 2
  returned p := if Wide.graphLookupExit (C:=C) p then some (Wide.graphLookupResume flagLabel p) else none

@[simp] theorem selectBlock_exit {C : ℕ} (sz dst tmp : Fin C) :
    (selectBlock sz dst tmp).exit=Guess.selectExit (C:=C) := by
  funext p; cases h : Guess.selectExit (C:=C) p <;> simp [Block.exit,selectBlock,h]

@[simp] theorem arithmeticBlock_exit {C : ℕ} (op : Wide.Command C) :
    (arithmeticBlock op).exit=Wide.exit (C:=C) := by
  funext p; cases h : Wide.doneFlag (C:=C) p <;> simp [Block.exit,arithmeticBlock,Wide.exit,h]

@[simp] theorem graphBlock_exit {C : ℕ} (zero counter dim acc : Fin C) :
    (graphBlock zero counter dim acc).exit=Wide.graphLookupExit (C:=C) := by
  funext p; cases h : Wide.graphLookupExit (C:=C) p <;> simp [Block.exit,graphBlock,h]

@[simp] theorem graphBlock_return {C : ℕ} (zero counter dim acc : Fin C) (bit : Bool) :
    (graphBlock zero counter dim acc).returned (Wide.graphReadPC (C:=C) bit)=some (flagLabel bit) := by
  cases bit <;> simp [graphBlock,Wide.graphLookupExit]

/-- The binary graph query has a bounded first return with its
precise graph bit and preserved live registers. For arbitrary
first returns, use graphBlock_return_is_exact below. -/
theorem graphBlock_replay {C N : ℕ} (zero counter dim acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hdc : dim≠counter) (hda : dim≠acc)
    (A : Fin N → Fin N → Bool) (s t row col : Fin N) (i : Fin (Wide.graphSize s t+2))
    (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hc : value (column counter ws)=row.val)
    (hd : value (column dim ws)=N) (ha : value (column acc ws)=col.val)
    (hcap : Wide.graphSize s t<2^ws.length) (hl : tape b=marker) (hw : Rows tape (b+1) ws)
    (hm : tape (b+1+C*ws.length)=marker) :
    let input := Wide.graphInput A s t
    let B := graphBlock zero counter dim acc
    let start := mapConfig leftPC (Wide.originStart (F:=3) i (b+1) tape)
    let scale := 4*(C*ws.length)+3
    ∃ as u ws', as.length≤ i.val+Wide.graphPrefix s t+4+(2*row.val+1)*scale+1+(Wide.graphOffset row col+1)*scale ∧
      FirstExit B.source input B.exit start as
        (Wide.graphReadState (C:=C) (A row col) (Wide.graphDataAt s t row col) b u) ∧
      BoundedTrace B.source input (b+1+C*ws.length) start as ∧ Rows u (b+1) ws' ∧ ws'.length=ws.length ∧
      (∀ p, p≠counter → p≠acc → column p ws'=column p ws) ∧
      (∀ x, x≤b ∨ b+C*ws.length<x → u x=tape x) := by
  obtain ⟨as,u,ws',hcost,h,hs,hu,hl',hc',hf⟩ := Wide.graph_lookup_costed_first_exit zero counter dim acc
    hzc hza hca hdc hda A s t row col i b tape ws hz hc hd ha hcap hl hw hm
  obtain ⟨h',hs'⟩ := h.singleChoice hs (0 : Fin 2)
  exact ⟨_,u,ws',by simpa only [List.length_replicate] using hcost,
    by simpa only [graphBlock_exit] using h',hs',hu,hl',hc',hf⟩

theorem graphBlock_return_is_exact {C n : ℕ} (zero counter dim acc : Fin C) (input : Fin n → Bool)
    {s u v : Config (Wide.graphLookupSize C) n} {w z : List (Fin 2)}
    (h : FirstExit (graphBlock zero counter dim acc).source input (graphBlock zero counter dim acc).exit s w u)
    (h' : FirstExit (graphBlock zero counter dim acc).source input (graphBlock zero counter dim acc).exit s z v) :
    u=v := by
  apply h.same_result _ h'
  intro p a d
  simp [graphBlock]

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
