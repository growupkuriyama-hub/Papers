import P13.PhysicalSpaceFence

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.SpaceFence

private def hop : Program 2 1 :=
  ⟨0,fun p _ _ _ => if p=0 then .next 1 false .stay .right else .accept⟩

-- The guest attempts to erase the simulated bit before stepping right.
-- Its write changes data, not the independently stored fence bit.
private def writeThenHop : Program 3 1 :=
  ⟨0,fun p _ _ _ => if p=0 then .next 1 false .stay .stay
    else if p=1 then .next 2 false .stay .right else .accept⟩

private def run (q : Nat) (M : Program q 1) (k : Nat) : Bool :=
  let input : Fin 0→Bool := Fin.elim0
  let start := encode (fenceConfig k (unboundedStart M : UnboundedState q 0))
  match read (unboundedStep (compile (guest M)) input) start (List.replicate 16 0) with
  | none => true
  | _ => false

#guard !(run 2 hop 0)
#guard run 2 hop 1
#guard !(run 3 writeThenHop 0)
#guard run 3 writeThenHop 1
#check @fenced_binary_all_prefixes
