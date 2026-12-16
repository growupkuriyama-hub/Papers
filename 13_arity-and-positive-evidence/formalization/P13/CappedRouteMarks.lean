import P13.CappedCompiledGrammar

/-! Marks on actual compiler routes. A marked rule is an occurrence in
a complete derivation, not a multiplicity. This is the interface needed
for the manuscript's rule thickness. -/
namespace P13.MCFG.CappedNativeChainTree

open P13.MCFG.FanOne (RuleId)
open CappedUnaryAdapter
variable {A N : Type} {d : ℕ} {G : Grammar A N}

def Route.tags {X Y : DLabel G (d:=d)} {es : List (Edit A d)} :
    Route G X Y es → List (RuleId G)
  | .nil _ => []
  | @Route.cons _ _ _ _ X Y _ e _ _ rest =>
      ⟨Y.val,stepShape G X Y e⟩ :: rest.tags

theorem Route.keep_use {X Y : DLabel G (d:=d)} {es : List (Edit A d)}
    (route : Route G X Y es) (t : Tree G X.val)
    {Z : N} {p : Shape A N G.fan Z} (h : Uses p t) :
    Uses p (Route.lift G route t) := by
  induction route with
  | nil => exact h
  | @cons X Y W e es legal rest ih =>
    exact ih _ (.down (0 : Fin 1) h)

theorem Route.use_tag {X Y : DLabel G (d:=d)} {es : List (Edit A d)}
    (route : Route G X Y es) (t : Tree G X.val)
    (p : RuleId G) (hp : p ∈ route.tags) : Uses p.2 (Route.lift G route t) := by
  induction route with
  | nil => simp [Route.tags] at hp
  | @cons X Y W e es legal rest ih =>
    change p ∈ ⟨Y.val,stepShape G X Y e⟩ :: rest.tags at hp
    rcases List.mem_cons.mp hp with rfl | hh
    · exact rest.keep_use _ (Uses.root _ _)
    · exact ih _ hh

end P13.MCFG.CappedNativeChainTree

namespace P13.MCFG.CappedPrivateLabels
open P13.Lower CappedRowAlignment CappedNativeChainTree CappedUnaryAdapter
open P13.MCFG.FanOne (RuleId)
open P13.MCFG.TupleLearning.NativeLearner (OldRule)
variable {A N : Type} (G : CountedMCFG A N)

theorem routeFrom_tags {H : Grammar A (Label G)} {d : ℕ}
    (es : List (Edit A d)) (L : Fin (es.length+1) → DLabel H (d:=d))
    (h : ∀ j : Fin es.length, stepShape H (L j.castSucc) (L j.succ) (es.get j) ∈ H.rules (L j.succ).val) :
    (routeFrom G es L h).tags =
      List.ofFn (fun j : Fin es.length => ⟨(L j.succ).val,stepShape H (L j.castSucc) (L j.succ) (es.get j)⟩) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [routeFrom,Route.tags,List.ofFn_succ]
    congr 1
    exact ih (fun j => L j.succ) (fun j => h j.succ)

theorem retagRoute_tags {H : Grammar A (Label G)} {d : ℕ} {X Y X' Y' : DLabel H (d:=d)}
    {es : List (Edit A d)} (hX : X=X') (hY : Y=Y') (p : Route H X Y es) :
    (retagRoute G hX hY p).tags = p.tags := by
  subst X'
  subst Y'
  rfl

theorem childRoute_tags (q : OldRule G) (i : ChildPosition G q) :
    (childRoute G q i).tags = List.ofFn (fun j : ChildStage G q i =>
      (show RuleId (compiled G) from tagged G (.inr (.inl ⟨q,i,j⟩)))) := by
  rw [childRoute,retagRoute_tags,routeFrom_tags]
  rfl

theorem headRoute_tags (q : OldRule G) :
    (headRoute G q).tags = List.ofFn (fun j : HeadStage G q =>
      (show RuleId (compiled G) from tagged G (.inr (.inr ⟨q,j⟩)))) := by
  rw [headRoute,retagRoute_tags,routeFrom_tags]
  rfl

end P13.MCFG.CappedPrivateLabels
