import P13.CappedPrivateLabels
import P13.MCFGTemplateEquality

/-! The finite singleton-terminal-block grammar. There is one core tag
per source rule and one unary tag per actual letter movement. -/
namespace P13.MCFG.CappedPrivateLabels

open P13.Lower CappedRowAlignment CappedNativeChainTree
open P13.MCFG.FanOne (RuleId)
open P13.MCFG.TupleLearning.NativeLearner (OldRule castRule castRule_good)
variable {A N : Type} (G : CountedMCFG A N)

def skeleton : Grammar A (Label G) :=
  ⟨fan G,fan_pos G,fun _ => ∅⟩

abbrev Tag := OldRule G ⊕ (ChildLabel G ⊕ HeadLabel G)

def childD (q : OldRule G) (i : ChildPosition G q) (k : ℕ)
    (hk : k ≤ (childEdits q.val.2.template i).length) :
    DLabel (skeleton G) (d:=G.grammar.fan (q.val.2.child i)) :=
  ⟨childAt G q i k hk,childAt_fan G q i k hk⟩

def headD (q : OldRule G) (k : ℕ) (hk : k ≤ (headEdits q.val.2.template).length) :
    DLabel (skeleton G) (d:=G.grammar.fan q.val.1) :=
  ⟨headAt G q k hk,headAt_fan G q k hk⟩

def finalChild (q : OldRule G) (i : ChildPosition G q) :=
  childD G q i (childEdits q.val.2.template i).length le_rfl

def tagged : Tag G → RuleId (skeleton G)
  | .inl q =>
    let X := headD G q 0 (Nat.zero_le _)
    ⟨X.val,⟨q.val.2.rank,fun i => (finalChild G q i).val,
      castRule X.property.symm (funext fun i => (finalChild G q i).property.symm)
        (coreTemplate q.val.2.template)⟩⟩
  | .inr (.inl ⟨q,i,k⟩) =>
    let X := childD G q i k (Nat.le_of_lt k.isLt)
    let Y := childD G q i (k+1) (Nat.succ_le_of_lt k.isLt)
    ⟨Y.val,stepShape (skeleton G) X Y ((childEdits q.val.2.template i).get k)⟩
  | .inr (.inr ⟨q,k⟩) =>
    let X := headD G q k (Nat.le_of_lt k.isLt)
    let Y := headD G q (k+1) (Nat.succ_le_of_lt k.isLt)
    ⟨Y.val,stepShape (skeleton G) X Y ((headEdits q.val.2.template).get k)⟩

def compiled : Grammar A (Label G) :=
  ⟨fan G,fan_pos G,fun X p => ∃ t, tagged G t = ⟨X,p⟩⟩

noncomputable def counted [Fintype N] : CountedMCFG A (Label G) := by
  classical
  letI : Fintype (Label G) := labelFintype G
  haveI : Fintype (Tag G) := inferInstance
  exact ⟨compiled G,old G G.start,G.rootFan,
    Finset.univ.image (tagged G),fun q => by
      rcases q with ⟨X,p⟩
      change ⟨X,p⟩ ∈ Finset.univ.image (tagged G) ↔ ∃ t, tagged G t = ⟨X,p⟩
      rw [Finset.mem_image]
      exact ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨t,Finset.mem_univ _,h⟩⟩⟩

theorem tagged_good (hG : G.grammar.Good) (t : Tag G) :
    (tagged G t).2.template.Ordered ∧ (tagged G t).2.template.NonAdjacent := by
  rcases t with q | (⟨q,i,k⟩ | ⟨q,k⟩)
  · have h := hG q.val.1 q.val.2 ((G.exactRules _).mp q.property)
    exact castRule_good _ _ _ ⟨core_ordered _ h.1,core_nonAdjacent _ h.2⟩
  · exact castRule_good _ _ _ ⟨CappedUnaryAdapter.ordered _,CappedUnaryAdapter.nonAdjacent _⟩
  · exact castRule_good _ _ _ ⟨CappedUnaryAdapter.ordered _,CappedUnaryAdapter.nonAdjacent _⟩

theorem compiled_good (hG : G.grammar.Good) : (compiled G).Good := by
  intro X p hp
  obtain ⟨t, he⟩ := hp
  change (⟨X,p⟩ : RuleId (skeleton G)).2.template.Ordered ∧
    (⟨X,p⟩ : RuleId (skeleton G)).2.template.NonAdjacent
  rw [←he]
  exact tagged_good G hG t

theorem compiled_rank [Fintype N] {r : ℕ} (hr : G.RuleRankLE r) :
    (counted G).RuleRankLE (max 1 r) := by
  intro X p hp
  obtain ⟨t, he⟩ := hp
  have h (t : Tag G) : (tagged G t).2.rank ≤ max 1 r := by
    rcases t with q | (⟨q,i,k⟩ | ⟨q,k⟩)
    · exact (hr q.val.1 q.val.2 ((G.exactRules _).mp q.property)).trans (le_max_right ..)
    · exact le_max_left ..
    · exact le_max_left ..
  change (⟨X,p⟩ : RuleId (skeleton G)).2.rank ≤ max 1 r
  rw [←he]
  exact h t


def routeFrom {H : Grammar A (Label G)} {d : ℕ}
    (es : List (CappedUnaryAdapter.Edit A d))
    (L : Fin (es.length+1) → DLabel H (d:=d))
    (h : ∀ j : Fin es.length, stepShape H (L j.castSucc) (L j.succ) (es.get j) ∈
      H.rules (L j.succ).val) : Route H (L 0) (L (Fin.last es.length)) es := by
  cases es with
  | nil => exact .nil _
  | cons e es =>
    have h₀ := h (show Fin ((e::es).length) from (0 : Fin (es.length+1)))
    exact .cons h₀ (routeFrom es (fun j => L j.succ) (fun j => h j.succ))

def retagRoute {H : Grammar A (Label G)} {d : ℕ} {X Y X' Y' : DLabel H (d:=d)}
    {es : List (CappedUnaryAdapter.Edit A d)} (hX : X=X') (hY : Y=Y') (p : Route H X Y es) :
    Route H X' Y' es := by
  subst X'
  subst Y'
  exact p

def childRoute (q : OldRule G) (i : ChildPosition G q) :
    Route (compiled G) ⟨old G (q.val.2.child i),rfl⟩ (finalChild G q i)
      (childEdits q.val.2.template i) := by
  let es := childEdits q.val.2.template i
  let L (k : Fin (es.length+1)) : DLabel (compiled G) (d:=G.grammar.fan (q.val.2.child i)) :=
    childD G q i k (Nat.le_of_lt_succ k.isLt)
  have h0 : L 0 = ⟨old G (q.val.2.child i),rfl⟩ := by
    apply Subtype.ext
    simp [L, childD,childAt]
  exact retagRoute G h0 rfl (routeFrom G es L (fun j => ⟨.inr (.inl ⟨q,i,j⟩),rfl⟩))

def headRoute (q : OldRule G) :
    Route (compiled G) (headD G q 0 (Nat.zero_le _)) ⟨old G q.val.1,rfl⟩
      (headEdits q.val.2.template) := by
  let es := headEdits q.val.2.template
  let L (k : Fin (es.length+1)) : DLabel (compiled G) (d:=G.grammar.fan q.val.1) :=
    headD G q k (Nat.le_of_lt_succ k.isLt)
  have hLast : L (Fin.last es.length) = ⟨old G q.val.1,rfl⟩ := by
    apply Subtype.ext
    simp [L,headD,headAt,es]
  exact retagRoute G rfl hLast (routeFrom G es L (fun j => ⟨.inr (.inr ⟨q,j⟩),rfl⟩))

open CappedCoreTreeReplay (CoreRoute)
def legalCore {X : N} (q : Shape A N G.grammar.fan X) (hq : q ∈ G.grammar.rules X) :
    CoreRoute G.grammar (compiled G) (old G) (fun _ => rfl) q := by
  let z : OldRule G := ⟨⟨X,q⟩,(G.exactRules _).mpr hq⟩
  exact ⟨headD G z 0 (Nat.zero_le _),finalChild G z,childRoute G z,
    headRoute G z,⟨.inl z,rfl⟩⟩

theorem compiled_forward {X : N} (t : Tree G.grammar X) :
    ∃ u : Tree (compiled G) (old G X), u.eval = t.eval :=
  ⟨CappedCoreTreeReplay.lift (legalCore G) t,CappedCoreTreeReplay.lift_eval (legalCore G) t⟩

end P13.MCFG.CappedPrivateLabels
