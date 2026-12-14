import P13.PhysicalDecodeOrdinal

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace DecodeOrdinalRegression

private def field (rank : ℕ) (column : ℕ) : ℕ :=
  match column with
  | 0 => 1
  | 1 | 4 => 2
  | 2 => rank
  | 3 => 4
  | 5 => 3
  | _ => 0

private def board (rank p : ℕ) : Symbol :=
  if p=0 ∨ p=61 then marker
  else if p<61 then payload ((field rank ((p-1)%10)).testBit ((p-1)/10))
  else TwoTrack.blank

private def P := compile decodeOrdinal
private def x : Fin 1→Bool := fun _ => false

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (p,_,_,_)) => some p
  | _ => none

private def flat {q : ℕ} (z : UnboundedState q 1) : UnboundedState q 1 :=
  match z with
  | some (some (p,i,j,t)) =>
    let a := (List.range 128).toArray.map t
    some (some (p,i,j,fun k => a[k]?.getD false))
  | z => z

private def run (tag : Option (Fin (controlSize DecodeOrdinalSize))) :
    ℕ→UnboundedState (controlSize DecodeOrdinalSize) 1→UnboundedState (controlSize DecodeOrdinalSize) 1
  | 0,z => z
  | k+1,z => if ctrl z=tag then z else
    let next := unboundedStep P x z 0
    run tag k (if k%64=0 then flat next else next)

private def trial (rank s I J word : ℕ) (kind : RankKind) : Bool :=
  let t := board rank
  let i : Fin 3 := 0
  let activeP := mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
    (mapConfig rightPC (mapConfig rightPC (driveStart unpackInputHead 4 i 1 t)))))
  let p := if kind=.active then activeP else kindStart kind i 0 t
  let tag := ctrl (encode (decodeOrdinalEnd kind p))
  let start := encode (decodeOrdinalStart i 0 t)
  match run tag 80000 start with
  | some (some (pc,_,_,u)) =>
    let v := fun col => value (List.ofFn (fun r : Fin 6 => u (2*(1+10*r.val+col)+1)))
    some pc==tag && (if kind=.active then v 8==s && v 7==I && v 6==J && v 2==word
      else (List.range 124).all (fun p => u p==pack t p))
  | _ => false

#guard trial 49 1 2 1 3 .active
#guard trial 2 0 0 0 0 .active
#guard trial 0 0 0 0 0 .accepting
#guard trial 1 0 0 0 0 .rejecting
#guard !(trial 49 0 2 1 3 .active)
#check @active_ordinal_case
#check @terminal_ordinal_case

end DecodeOrdinalRegression
