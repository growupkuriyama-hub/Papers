import P13.PhysicalCounting.TwoTrackCommandPad
import P13.PhysicalCounting.TwoTrackVertexReturn

/-! The graph-independent prefix of Paper 11's command-block
library: bounded vertex selection, arithmetic calls and uniform
padding of their finite-control types. No literal-graph lookup is
included in this adaptation. -/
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


end P11.Complexity.WorkTape.TwoTrack.CommandLoop
