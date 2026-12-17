import P11.RankedGrammarBridge

namespace P11.GroundTrees.MarkerDecoder

mutual
  def outerEq (s t : Outer) : Decidable (s = t) :=
    match s,t with
    | .param i,.param j =>
      if h : i = j then isTrue (congrArg Outer.param h)
      else isFalse fun e => h (Outer.param.inj e)
    | .term f xs,.term g ys =>
      if h : f = g then
        match outerForestEq xs ys with
        | isTrue e => isTrue (by rw [h,e])
        | isFalse e => isFalse (fun h => e (Outer.term.inj h).2)
      else isFalse fun e => h (Outer.term.inj e).1
    | .call f xs,.call g ys =>
      if h : f = g then
        match outerArgsEq xs ys with
        | isTrue e => isTrue (by rw [h,e])
        | isFalse e => isFalse (fun h => e (Outer.call.inj h).2)
      else isFalse fun e => h (Outer.call.inj e).1
    | .param _, .term .. | .param _, .call .. | .term .., .param _
    | .term .., .call .. | .call .., .param _ | .call .., .term .. =>
      isFalse (by intro h; cases h)
  def outerForestEq (xs ys : List Outer) : Decidable (xs = ys) :=
    match xs,ys with
    | [],[] => isTrue rfl
    | [], _::_ | _::_,[] => isFalse (by intro h; cases h)
    | x::xs,y::ys =>
      match outerEq x y,outerForestEq xs ys with
      | isTrue h,isTrue e => isTrue (by rw [h,e])
      | isFalse h,_ => isFalse fun e => h (List.cons.inj e).1
      | _,isFalse h => isFalse fun e => h (List.cons.inj e).2
  def outerArgsEq (xs ys : List (Nat × Outer)) : Decidable (xs = ys) :=
    match xs,ys with
    | [],[] => isTrue rfl
    | [], _::_ | _::_,[] => isFalse (by intro h; cases h)
    | (i,x)::xs,(j,y)::ys =>
      if hij : i = j then
        match outerEq x y,outerArgsEq xs ys with
        | isTrue h,isTrue e => isTrue (by rw [hij,h,e])
        | isFalse h,_ => isFalse fun e => h (Prod.mk.inj (List.cons.inj e).1).2
        | _,isFalse h => isFalse fun e => h (List.cons.inj e).2
      else isFalse fun e => hij (Prod.mk.inj (List.cons.inj e).1).1
end

instance : DecidableEq Outer := outerEq

universe u
variable {k : Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → RankValue i.val → B i}

namespace RankedOp

/-- Match ordered syntax and the operand tuple without evaluating equality
    of observer functions or inspecting a proof of validity. -/
def sameApplication {f : RankedOp h} (p : f.Presentation)
    (xs : (i : Fin f.arity) → RankValue (f.arg i).val) (t : Template) : Bool :=
  decide (detach t = p.outer) &&
    (List.finRange f.arity).all (fun i => decide (operandEnv t i.val = some (xs i).val))

theorem sameApplication_spec {f : RankedOp h} (p : f.Presentation)
    (xs : (i : Fin f.arity) → RankValue (f.arg i).val) (t : Template) :
    sameApplication p xs t = true ↔ detach t = p.outer ∧
      ∀ i : Fin f.arity, operandEnv t i.val = some (xs i).val := by
  simp [sameApplication,List.all_eq_true]

def searchApplication {f : RankedOp h} (ranks : Nat → Option Nat)
    (p : f.Presentation) (xs : (i : Fin f.arity) → RankValue (f.arg i).val) :
    List Template :=
  (recoveredTemplates ranks f.profile f.out.val (f.eval xs).val).filter (sameApplication p xs)

theorem searchApplication_spec {f : RankedOp h} (ranks : Nat → Option Nat)
    (p : f.Presentation) (xs : (i : Fin f.arity) → RankValue (f.arg i).val) (t : Template) :
    t ∈ searchApplication ranks p xs ↔ f.Encodes ranks p xs t := by
  constructor
  · intro ht
    obtain ⟨hr,hm⟩ := List.mem_filter.mp ht
    have hv := (recoveredTemplates_sound hr).2
    exact ⟨hv,(sameApplication_spec p xs t).mp hm |>.1,(sameApplication_spec p xs t).mp hm |>.2⟩
  · intro e
    exact List.mem_filter.mpr ⟨encodes_recovered e,(sameApplication_spec p xs t).mpr
      ⟨e.outer_eq,e.inputs⟩⟩

theorem searchApplication_count {f : RankedOp h} (ranks : Nat → Option Nat)
    (p : f.Presentation) (xs : (i : Fin f.arity) → RankValue (f.arg i).val) :
    (searchApplication ranks p xs).length ≤
      Nat.factorial (MarkerSearch.markers f.profile).length *
        (nodeCount (f.eval xs).val)^(MarkerSearch.markers f.profile).length :=
  (List.length_filter_le _ _).trans (recoveredTemplates_count _ _ _ _)

end RankedOp
end P11.GroundTrees.MarkerDecoder
