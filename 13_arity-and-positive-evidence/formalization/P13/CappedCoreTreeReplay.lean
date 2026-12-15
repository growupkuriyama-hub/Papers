import P13.CappedNativeChainTree

/-! Forward derivation replay from supplied private routes and legal
transformed core shapes. The certificate describes syntax, not a language
inclusion assumption. -/
namespace P13.MCFG.CappedCoreTreeReplay
open CappedRowAlignment
open CappedNativeChainTree
open P13.MCFG.TupleLearning.NativeLearner (castTuple castRule castRule_eval castTuple_cancel)

variable {A N M : Type} (G : Grammar A N) (H : Grammar A M)
variable (embed : N → M) (sameFan : ∀ X, H.fan (embed X) = G.fan X)

structure CoreRoute {X : N} (q : Shape A N G.fan X) where
  coreHead : DLabel H (d:=G.fan X)
  coreChild : (i : Fin q.rank) → DLabel H (d:=G.fan (q.child i))
  inRoute : ∀ i, Route H ⟨embed (q.child i),sameFan (q.child i)⟩ (coreChild i)
    (childEdits q.template i)
  outRoute : Route H coreHead ⟨embed X,sameFan X⟩ (headEdits q.template)
  legal : ⟨q.rank, fun i => (coreChild i).val,
      castRule coreHead.property.symm (funext fun i => (coreChild i).property.symm)
        (coreTemplate q.template)⟩ ∈ H.rules coreHead.val

variable {G H embed sameFan}
variable {X : N} {q : Shape A N G.fan X}

def CoreRoute.node (c : CoreRoute G H embed sameFan q)
    (kids : ∀ i, Tree H (embed (q.child i))) : Tree H (embed X) :=
  Route.lift H c.outRoute
    (.node _ c.legal (fun i => Route.lift H (c.inRoute i) (kids i)))

theorem CoreRoute.eval (c : CoreRoute G H embed sameFan q)
    (kids : ∀ i, Tree H (embed (q.child i))) :
    castTuple (sameFan X) (c.node kids).eval =
      q.template.eval (fun i => castTuple (sameFan (q.child i)) (kids i).eval) := by
  unfold CoreRoute.node
  rw [Route.eval]
  let x := fun i => castTuple (sameFan (q.child i)) (kids i).eval
  let y := fun i => CappedUnaryAdapter.replay (childEdits q.template i) (x i)
  have hI (i) : castTuple (c.coreChild i).property (Route.lift H (c.inRoute i) (kids i)).eval = y i :=
    Route.eval H _ _
  have hArg : (fun i => castTuple (c.coreChild i).property.symm (y i)) =
      fun i => (Route.lift H (c.inRoute i) (kids i)).eval :=
    funext fun i => by rw [←hI i,castTuple_cancel]
  have hh := castRule_eval c.coreHead.property.symm
      (funext fun i => (c.coreChild i).property.symm) (coreTemplate q.template) y
  have hArg' : (fun i => castTuple (congrFun (funext fun j => (c.coreChild j).property.symm) i) (y i)) =
      fun i => (Route.lift H (c.inRoute i) (kids i)).eval := hArg
  rw [hArg'] at hh
  change CappedUnaryAdapter.replay (headEdits q.template)
    (castTuple c.coreHead.property ((castRule c.coreHead.property.symm
      (funext fun i => (c.coreChild i).property.symm) (coreTemplate q.template)).eval
      (fun i => (Route.lift H (c.inRoute i) (kids i)).eval))) = q.template.eval x
  rw [hh,castTuple_cancel]
  exact finite_rule_replay q.template x

variable (route : ∀ {X} (q : Shape A N G.fan X), q ∈ G.rules X → CoreRoute G H embed sameFan q)

def lift : ∀ {X}, Tree G X → Tree H (embed X)
  | _, .node q legal kids => (route q legal).node (fun i => lift (kids i))

theorem lift_eval (t : Tree G X) :
    castTuple (sameFan X) (lift route t).eval = t.eval := by
  induction t with
  | node q legal kids ih =>
    change castTuple (sameFan _) ((route q legal).node (fun i => lift route (kids i))).eval = _
    rw [CoreRoute.eval]
    change q.template.eval (fun i => castTuple (sameFan _) (lift route (kids i)).eval) =
      q.template.eval (fun i => (kids i).eval)
    exact congrArg q.template.eval (funext ih)

end P13.MCFG.CappedCoreTreeReplay
