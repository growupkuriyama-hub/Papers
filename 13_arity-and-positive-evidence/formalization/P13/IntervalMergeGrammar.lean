import P13.IntervalMergeNativeEval
import P13.MCFGPostorder

/-! The untrimmed grammar of interval-decorated nonterminals. The
two directions of tree simulation are relative to the semantic rule
sets, not to lucky parsing choices. -/
namespace P13.IntervalMerge.Whole
open P11.FixedTyping P13.MCFG Native
variable {A N : Type*} (G : Grammar A N)

abbrev Label := (X : N) × Cuts (G.fan X)

def outputFan (X : Label G) := fanOf X.2

def OrderedOnly : Prop :=
  ∀ X (r : Shape A N G.fan X),r∈G.rules X → r.template.Ordered

noncomputable def liftShape {X : N} (b : Cuts (G.fan X)) (r : Shape A N G.fan X)
    (h : r.template.Ordered) : Shape A (Label G) (outputFan G) ⟨X,b⟩ := by
  let hf (j : Fin r.rank) := G.fan_pos (r.child j)
  let child (j : Fin r.rank) : Label G := ⟨r.child j,childCuts r.template b (G.fan_pos X) h hf j⟩
  have he : childFan r.template b=(fun j => outputFan G (child j)) :=
    funext (fun j => (childCuts_fan r.template b (G.fan_pos X) h hf j).symm)
  exact ⟨r.rank,child,he ▸ nativeRule r.template b (G.fan_pos X) h hf⟩

theorem liftShape_rank {X : N} (b : Cuts (G.fan X)) (r : Shape A N G.fan X)
    (h : r.template.Ordered) : (liftShape G b r h).rank=r.rank := rfl

noncomputable def grammar (h : OrderedOnly G) : Grammar A (Label G) where
  fan := outputFan G
  fan_pos X := fanOf_pos X.2
  rules X := {q | ∃ r : Shape A N G.fan X.1,∃ hr : r∈G.rules X.1,
    liftShape G X.2 r (h X.1 r hr)=q}

theorem liftShape_good {X : N} (b : Cuts (G.fan X)) (r : Shape A N G.fan X)
    (h : r.template.Ordered) : (liftShape G b r h).template.Ordered ∧
      (liftShape G b r h).template.NonAdjacent := by
  unfold liftShape
  have hp := nativeRule_ordered r.template b (G.fan_pos X) h (fun j => G.fan_pos (r.child j))
  have hq := nativeRule_separated r.template b (G.fan_pos X) h (fun j => G.fan_pos (r.child j))
  have change_arity {fan fan' : Fin r.rank→ℕ} (e : fan=fan') (p : Rule A (fanOf b) fan)
      (hp : p.Ordered ∧ p.NonAdjacent) : (e ▸ p : Rule A (fanOf b) fan').Ordered ∧
        (e ▸ p : Rule A (fanOf b) fan').NonAdjacent := by subst fan'; exact hp
  exact change_arity _ _ ⟨hp,hq⟩

theorem grammar_good (h : OrderedOnly G) : (grammar G h).Good := by
  intro X r hr
  obtain ⟨p,hp,rfl⟩ := hr
  exact liftShape_good G X.2 p (h X.1 p hp)

theorem liftShape_evaluates {X : N} (b : Cuts (G.fan X)) (r : Shape A N G.fan X)
    (h : r.template.Ordered) (xs : (j : Fin r.rank) → Tuple A (G.fan (r.child j))) :
    (liftShape G b r h).template.eval
      (fun j => mergeTuple (childCuts r.template b (G.fan_pos X) h (fun i => G.fan_pos (r.child i)) j)
        (G.fan_pos (r.child j)) (xs j)) = mergeTuple b (G.fan_pos X) (r.template.eval xs) := by
  let hf (j : Fin r.rank) := G.fan_pos (r.child j)
  let f : Fin r.rank→ℕ := childFan r.template b
  let f' : Fin r.rank→ℕ := fun j => fanOf (childCuts r.template b (G.fan_pos X) h hf j)
  let p := nativeRule r.template b (G.fan_pos X) h hf
  have he : f=f' := funext (fun j => (childCuts_fan r.template b (G.fan_pos X) h hf j).symm)
  let y (j : Fin r.rank) : Tuple A (f' j) :=
    mergeTuple (childCuts r.template b (G.fan_pos X) h hf j) (hf j) (xs j)
  have cast_eval {f f' : Fin r.rank→ℕ} (e : f=f') (p : Rule A (fanOf b) f)
      (y : (j : Fin r.rank) → Tuple A (f' j)) :
      (e ▸ p : Rule A (fanOf b) f').eval y = p.eval
        (fun j k => y j ⟨k.val,(congrFun e j) ▸ k.isLt⟩) := by
    subst f'
    rfl
  change (he ▸ p : Rule A (fanOf b) f').eval y = _
  rw [cast_eval]
  exact rule_evaluation r.template b (G.fan_pos X) h hf xs

theorem forward (h : OrderedOnly G) {X : N} (t : Tree G X) (b : Cuts (G.fan X)) :
    ∃ q : Tree (grammar G h) ⟨X,b⟩,q.eval=mergeTuple b (G.fan_pos X) t.eval := by
  classical
  induction t with
  | @node X r hr kids ih =>
    let p := liftShape G b r (h X r hr)
    have hP : p∈(grammar G h).rules ⟨X,b⟩ := ⟨r,hr,rfl⟩
    let cut (j : Fin r.rank) :=
      childCuts r.template b (G.fan_pos X) (h X r hr) (fun i => G.fan_pos (r.child i)) j
    let next (j : Fin p.rank) := (ih j (cut j)).choose
    refine ⟨.node p hP next,?_⟩
    change p.template.eval (fun j => (next j).eval)=_
    have hh : (fun j => (next j).eval) =
        (fun j => mergeTuple (cut j) (G.fan_pos (r.child j)) (kids j).eval) := by
      funext j
      exact (ih j (cut j)).choose_spec
    rw [hh]
    exact liftShape_evaluates G b r (h X r hr) (fun j => (kids j).eval)

theorem backward (h : OrderedOnly G) {X : Label G} (t : Tree (grammar G h) X) :
    ∃ q : Tree G X.1,t.eval=mergeTuple X.2 (G.fan_pos X.1) q.eval := by
  classical
  induction t with
  | @node X r hr kids ih =>
    obtain ⟨p,hp,he⟩ := hr
    subst r
    let q (j : Fin p.rank) := (ih j).choose
    refine ⟨.node p hp q,?_⟩
    change (liftShape G X.2 p (h X.1 p hp)).template.eval (fun j => (kids j).eval)=_
    have hh : (fun j => (kids j).eval) =
      (fun j => mergeTuple
        (childCuts p.template X.2 (G.fan_pos X.1) (h X.1 p hp) (fun i => G.fan_pos (p.child i)) j)
        (G.fan_pos (p.child j)) (q j).eval) := funext (fun j => (ih j).choose_spec)
    rw [hh]
    exact liftShape_evaluates G X.2 p (h X.1 p hp) (fun j => (q j).eval)

end P13.IntervalMerge.Whole
