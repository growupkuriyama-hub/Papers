import P13.PhysicalBankSource
import P13.PhysicalSourceRead

/-! A physical dispatch table for the original program's finite
action. The observed input symbol, observed work bit and valid
source control are already in the compiled caller's control.
One source command selects the actual original instruction and
preserves both heads and every workspace bit. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Counter

def directionCode : Direction→Fin 3
  | .stay => 0
  | .left => 1
  | .right => 2

def codeDirection (x : Fin 3) : Direction :=
  if x=0 then .stay else if x=1 then .left else .right

theorem direction_roundtrip (d : Direction) : codeDirection (directionCode d)=d := by
  cases d <;> decide

abbrev ActionPayload (q : ℕ) := Fin q×(Fin 2×(Fin 3×Fin 3))
abbrev ActionWidth (q : ℕ) := 2+q*(2*(3*3))
abbrev ActionStartWidth (q : ℕ) := q*(4*2)

def tCode (b : Bool) : Fin 2 := finTwoEquiv.symm b

def payloadOrdinal (q : ℕ) : ActionPayload q ≃ Fin (q*(2*(3*3))) :=
  (((Equiv.refl (Fin q)).prodCongr
    (((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv))).trans finProdFinEquiv

def actionTag {q : ℕ} : Instruction q→Fin (ActionWidth q)
  | .accept => leftPC 0
  | .reject => leftPC 1
  | .next p v di dj => rightPC (payloadOrdinal q (p,tCode v,directionCode di,directionCode dj))

def fromActionTag {q : ℕ} (tag : Fin (ActionWidth q)) : Instruction q :=
  match finSumFinEquiv.symm tag with
  | .inl u => if u=0 then .accept else .reject
  | .inr v =>
    let (p,b,di,dj) := (payloadOrdinal q).symm v
    .next p (finTwoEquiv b) (codeDirection di) (codeDirection dj)

theorem actionTag_roundtrip {q : ℕ} (i : Instruction q) : fromActionTag (actionTag i)=i := by
  cases i with
  | accept => rfl
  | reject => rfl
  | next p b di dj =>
    simp [fromActionTag,actionTag,rightPC,tCode,direction_roundtrip]

def requestOrdinal (q : ℕ) : (Fin q×(Fin 4×Fin 2)) ≃ Fin (ActionStartWidth q) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

def requestTag {q : ℕ} (p : Fin q) (u : InputSymbol) (b : Bool) : Fin (ActionStartWidth q) :=
  requestOrdinal q (p,symbolPC u,tCode b)

def actionSelect {q c : ℕ} (M : Program q c) : Source (ActionStartWidth q+ActionWidth q) c where
  initial := leftPC (requestTag M.initial .leftEnd false)
  action pc _ x a :=
    match finSumFinEquiv.symm pc with
    | .inl t =>
      let (p,u,b) := (requestOrdinal q).symm t
      .next (rightPC (actionTag (M.action p (tagSymbol u) (finTwoEquiv b) a))) x .stay .stay
    | .inr _ => .next pc x .stay .stay

def actionEntry {q n : ℕ} (p : Fin q) (u : InputSymbol) (b : Bool) (i : Fin (n+2)) (j : ℕ)
    (t : ℕ→Symbol) : Config (ActionStartWidth q+ActionWidth q) n :=
  some (some (leftPC (requestTag p u b),i,j,t))

def actionReturn {q n : ℕ} (inst : Instruction q) (i : Fin (n+2)) (j : ℕ)
    (t : ℕ→Symbol) : Config (ActionStartWidth q+ActionWidth q) n :=
  some (some (rightPC (actionTag inst),i,j,t))

theorem actionSelect_step {q c n : ℕ} (M : Program q c) (x : Fin n→Bool) (a : Fin c)
    (p : Fin q) (u : InputSymbol) (b : Bool) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol) :
    TwoTrack.step (actionSelect M) x (actionEntry p u b i j t) a=
      actionReturn (M.action p u b a) i j t := by
  simp [TwoTrack.step,actionEntry,actionReturn,actionSelect,requestTag,leftPC,tCode,tagSymbol_roundtrip,
    move,moveNat,put_same]

theorem compiled_source_dispatch {q c n : ℕ} (M : Program q c) (x : Fin n→Bool) (a : Fin c)
    (p : Fin q) (u : InputSymbol) (b : Bool) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol) :
    let as := [a,a,a,a]
    Within (compile (actionSelect M)) x (2*j+1) (encode (actionEntry p u b i j t)) as ∧
    read (unboundedStep (compile (actionSelect M)) x) (encode (actionEntry p u b i j t)) as =
      encode (actionReturn (M.action p u b a) i j t) := by
  have hS : BoundedTrace (actionSelect M) x j (actionEntry p u b i j t) [a] := by
    refine .cons (show head (actionEntry p u b i j t)≤j from le_rfl) ?_
    rw [actionSelect_step]
    exact .nil le_rfl
  refine ⟨hS.expand,?_⟩
  rw [four_steps,actionSelect_step]

end P13.Diagnostics.Indexed.PhysicalAdapter
