import P13.CappedRuleReplay
import P13.NativeTargetCasts

/-! Build a real native parse-tree segment from a legal route of unary
adapter shapes. This lifts tuple replay to derivation-tree semantics
across fresh labels of the same fan-out. -/
namespace P13.MCFG.CappedNativeChainTree

open CappedUnaryAdapter
open P13.MCFG.TupleLearning.NativeLearner (castTuple castRule castRule_eval castTuple_cancel)
variable {A N : Type} (G : Grammar A N) {d : ℕ}

abbrev DLabel := {X : N // G.fan X = d}

def stepShape (X Y : DLabel G (d:=d)) (e : Edit A d) :
    Shape A N G.fan Y.val where
  rank := 1
  child := fun _ => X.val
  template := castRule Y.property.symm (funext fun _ => X.property.symm) (rule e)

inductive Route : (X Y : DLabel G (d:=d)) → List (Edit A d) → Type where
  | nil (X) : Route X X []
  | cons {X Y Z : DLabel G (d:=d)} {e : Edit A d} {es : List (Edit A d)}
      (legal : stepShape G X Y e ∈ G.rules Y.val) (rest : Route Y Z es) : Route X Z (e::es)

def Route.lift {X Y : DLabel G (d:=d)} {es : List (Edit A d)} :
    Route G X Y es → Tree G X.val → Tree G Y.val
  | .nil _, t => t
  | .cons legal rest, t => rest.lift (.node _ legal (fun _ => t))

theorem step_eval (X Y : DLabel G (d:=d)) (e : Edit A d)
    (legal : stepShape G X Y e ∈ G.rules Y.val) (t : Tree G X.val) :
    castTuple Y.property (Tree.node _ legal (fun _ => t)).eval =
      (rule e).eval (fun _ => castTuple X.property t.eval) := by
  change castTuple Y.property ((castRule Y.property.symm (funext fun _ => X.property.symm)
    (rule e)).eval (fun _ => t.eval)) = _
  have hh := castRule_eval Y.property.symm (funext fun _ : Fin 1 => X.property.symm)
    (rule e) (fun _ => castTuple X.property t.eval)
  have hArgs : (fun j : Fin 1 => castTuple (congrFun (funext fun _ : Fin 1 => X.property.symm) j)
       (castTuple X.property t.eval)) = (fun _ => t.eval) :=
    funext fun j => castTuple_cancel X.property t.eval
  rw [hArgs] at hh
  rw [hh,castTuple_cancel]

theorem Route.eval {X Y : DLabel G (d:=d)} {es : List (Edit A d)}
    (p : Route G X Y es) (t : Tree G X.val) :
    castTuple Y.property (Route.lift G p t).eval = replay es (castTuple X.property t.eval) := by
  induction p with
  | nil X => rfl
  | @cons X Y Z e es legal rest ih =>
    change castTuple Z.property (Route.lift G rest (.node _ legal (fun _ => t))).eval = _
    rw [ih,step_eval]
    rfl

theorem Route.nodes {X Y : DLabel G (d:=d)} {es : List (Edit A d)}
    (p : Route G X Y es) (t : Tree G X.val) :
    (Route.lift G p t).nodes = t.nodes + es.length := by
  induction p with
  | nil X => simp [Route.lift]
  | @cons X Y Z e es legal rest ih =>
    change (Route.lift G rest (.node _ legal (fun _ => t))).nodes = _
    rw [ih]
    simp [Tree.nodes,List.ofFn_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

end P13.MCFG.CappedNativeChainTree
