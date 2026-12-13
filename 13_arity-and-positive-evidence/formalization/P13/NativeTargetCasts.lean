import P13.NativeRuleReplay

/-! Retag a true grammar rule with the learner's finite fan-out sorts.
Both the term shape and every component of its eval are transported
by equality, without permuting variables or inserting any symbols. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower

variable {A N : Type*} {d e r f : ℕ} {ar br : Fin r → ℕ}

def castTuple (h : d=e) (x : Tuple A d) : Tuple A e :=
  fun j => x (Fin.cast h.symm j)

@[simp] theorem castTuple_rfl (x : Tuple A d) : castTuple rfl x=x := rfl

@[simp] theorem castTuple_cancel (h : d=e) (x : Tuple A d) :
    castTuple h.symm (castTuple h x)=x := by
  subst e
  rfl

def castRule (h : d=e) (hc : ar=br) (p : Rule A d ar) : Rule A e br :=
  h ▸ hc ▸ p

theorem castRule_good (h : d=e) (hc : ar=br) (p : Rule A d ar)
    (hp : p.Ordered ∧ p.NonAdjacent) : (castRule h hc p).Ordered ∧ (castRule h hc p).NonAdjacent := by
  subst e
  subst br
  exact hp

theorem castRule_eval (h : d=e) (hc : ar=br) (p : Rule A d ar)
    (xs : ∀ j, Tuple A (ar j)) :
    (castRule h hc p).eval (fun j => castTuple (congrFun hc j) (xs j)) =
      castTuple h (p.eval xs) := by
  subst e
  subst br
  rfl

variable (G : Grammar A N) (hF : ∀ X, G.fan X≤f)

def targetSort (X : N) : Fin f := ⟨G.fan X-1,by have := G.fan_pos X; have := hF X; omega⟩

theorem targetSort_spec (X : N) : G.fan X=(targetSort G hF X).val+1 := by
  have := G.fan_pos X
  simp only [targetSort]
  omega

theorem targetSort_root {X : N} (h : G.fan X=1) (hf : 0<f) :
    targetSort G hF X=root hf := by
  apply Fin.ext
  simp [targetSort,h,root]

def targetTuple (X : N) (x : Tuple A (G.fan X)) : Objects A f (targetSort G hF X) :=
  castTuple (targetSort_spec G hF X) x

def targetOperation (hGood : G.Good) {X : N} (q : Shape A N G.fan X)
    (hq : q∈G.rules X) :
    Operation A q.rank (fun j => targetSort G hF (q.child j)) (targetSort G hF X) :=
  ⟨castRule (targetSort_spec G hF X) (funext fun j => targetSort_spec G hF (q.child j)) q.template,
    castRule_good _ _ _ (hGood X q hq)⟩

theorem targetOperation_eval (hGood : G.Good) {X : N} (q : Shape A N G.fan X)
    (hq : q∈G.rules X) (xs : ∀ j, Tuple A (G.fan (q.child j))) :
    (targetOperation G hF hGood q hq).val.eval (fun j => targetTuple G hF (q.child j) (xs j)) =
      targetTuple G hF X (q.template.eval xs) :=
  castRule_eval _ _ _ _

end P13.MCFG.TupleLearning.NativeLearner
