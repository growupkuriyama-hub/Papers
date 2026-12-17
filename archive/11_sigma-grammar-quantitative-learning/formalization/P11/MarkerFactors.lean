import P11.MarkerSearchBound

namespace P11.GroundTrees.MarkerDecoder

/-- Ordinary outer template syntax: a call refers to a separately stored
    operand, not to an inlined operand body. Arguments are keyed by slot,
    so a permutation of exits need not be an argument permutation. -/
inductive Outer where
  | term (f : Nat) (children : List Outer)
  | param (j : Nat)
  | call (i : Nat) (args : List (Nat × Outer))

structure Operand where
  index : Nat
  rank : Nat
  tree : Tree

mutual
  def detach : Template → Outer
    | .term f ts => .term f (detachForest ts)
    | .param j => .param j
    | .call i b => .call i (detachArgs b)
  def detachForest : List Template → List Outer
    | [] => []
    | t :: ts => detach t :: detachForest ts
  def detachArgs : Body → List (Nat × Outer)
    | .slot j t => [(j,detach t)]
    | .term _ bs => detachArgsForest bs
  def detachArgsForest : List Body → List (Nat × Outer)
    | [] => []
    | b :: bs => detachArgs b ++ detachArgsForest bs
end

mutual
  theorem detachArgs_eq : ∀ b : Body,
      detachArgs b = (arguments b).map (fun jt => (jt.1,detach jt.2))
    | .slot _ _ => rfl
    | .term _ bs => detachArgsForest_eq bs
  theorem detachArgsForest_eq : ∀ bs : List Body,
      detachArgsForest bs = (argumentsForest bs).map (fun jt => (jt.1,detach jt.2))
    | [] => rfl
    | b :: bs => by simp [detachArgsForest,argumentsForest,detachArgs_eq b,detachArgsForest_eq bs]
end

mutual
  def operands : Template → List Operand
    | .param _ => []
    | .term _ ts => operandsForest ts
    | .call i b => ⟨i,(arguments b).length,skeleton b⟩ :: operandsArgs b
  def operandsForest : List Template → List Operand
    | [] => []
    | t :: ts => operands t ++ operandsForest ts
  def operandsArgs : Body → List Operand
    | .slot _ t => operands t
    | .term _ bs => operandsArgsForest bs
  def operandsArgsForest : List Body → List Operand
    | [] => []
    | b :: bs => operandsArgs b ++ operandsArgsForest bs
end

namespace Operand

def key (o : Operand) : Nat × Nat := (o.index,o.rank)

end Operand

mutual
  theorem operand_profile (ranks : Nat → Option Nat) :
      ∀ t : Template, (operands t).map Operand.key = (inspect ranks t).calls
    | .param _ => rfl
    | .term f ts => by simp [operands,inspect,checkNode,operand_profileForest ranks ts]
    | .call i b => by simp [operands,inspect,Operand.key,operand_profileArgs ranks b]
  theorem operand_profileForest (ranks : Nat → Option Nat) :
      ∀ ts : List Template, (operandsForest ts).map Operand.key = (inspectForest ranks ts).calls
    | [] => rfl
    | t :: ts => by simp [operandsForest,inspectForest,joinInfo,operand_profile ranks t,
        operand_profileForest ranks ts]
  theorem operand_profileArgs (ranks : Nat → Option Nat) :
      ∀ b : Body, (operandsArgs b).map Operand.key = (inspectBody ranks b).calls
    | .slot _ t => operand_profile ranks t
    | .term f ts => by simp [operandsArgs,inspectBody,checkNode,operand_profileArgsForest ranks ts]
  theorem operand_profileArgsForest (ranks : Nat → Option Nat) :
      ∀ ts : List Body, (operandsArgsForest ts).map Operand.key = (inspectBodyForest ranks ts).calls
    | [] => rfl
    | t :: ts => by simp [operandsArgsForest,inspectBodyForest,joinInfo,operand_profileArgs ranks t,
        operand_profileArgsForest ranks ts]
end

mutual
  theorem arguments_operands {x : Operand} :
      ∀ (b : Body) (jt : Nat × Template), jt ∈ arguments b → x ∈ operands jt.2 → x ∈ operandsArgs b
    | .slot j t, jt, h, hx => by
      have e : jt = (j,t) := List.mem_singleton.mp h
      subst jt
      exact hx
    | .term _ bs, jt, h, hx => argumentsForest_operands bs jt h hx
  theorem argumentsForest_operands {x : Operand} :
      ∀ (bs : List Body) (jt : Nat × Template), jt ∈ argumentsForest bs →
        x ∈ operands jt.2 → x ∈ operandsArgsForest bs
    | [], _, h, _ => by simp [argumentsForest] at h
    | b :: bs, jt, h, hx => by
      rcases List.mem_append.mp h with hb | hbs
      · exact List.mem_append_left _ (arguments_operands b jt hb hx)
      · exact List.mem_append_right _ (argumentsForest_operands bs jt hbs hx)
end

mutual
  theorem operand_rank {ranks : Nat → Option Nat} {x : Operand} :
      ∀ t : Template, localValid ranks t → x ∈ operands t → hasRank x.rank x.tree = true
    | .param _, _, hx => by simp [operands] at hx
    | .term _ ts, hv, hx => operand_rankForest ts hv.2 hx
    | .call i b, hv, hx => by
      rcases List.mem_cons.mp hx with he | hm
      · subst x
        exact (hasRank_spec _ _).mpr ⟨(arguments b).map Prod.fst,skeleton_hole_labels b,
          by simpa using hv.1⟩
      · exact operand_rankArgs b hv.2 hm
  theorem operand_rankForest {ranks : Nat → Option Nat} {x : Operand} :
      ∀ ts : List Template, localValidForest ranks ts → x ∈ operandsForest ts →
        hasRank x.rank x.tree = true
    | [], _, hx => by simp [operandsForest] at hx
    | t :: ts, hv, hx => by
      exact (List.mem_append.mp hx).elim (operand_rank t hv.1) (operand_rankForest ts hv.2)
  theorem operand_rankArgs {ranks : Nat → Option Nat} {x : Operand} :
      ∀ b : Body, localValidBody ranks b → x ∈ operandsArgs b → hasRank x.rank x.tree = true
    | .slot _ t, hv, hx => operand_rank t hv hx
    | .term _ ts, hv, hx => operand_rankArgsForest ts hv.2 hx
  theorem operand_rankArgsForest {ranks : Nat → Option Nat} {x : Operand} :
      ∀ ts : List Body, localValidBodyForest ranks ts → x ∈ operandsArgsForest ts →
        hasRank x.rank x.tree = true
    | [], _, hx => by simp [operandsArgsForest] at hx
    | b :: bs, hv, hx => by
      exact (List.mem_append.mp hx).elim (operand_rankArgs b hv.1) (operand_rankArgsForest bs hv.2)
end

def lookup {X : Type} (xs : List X) (key : X → Nat) (i : Nat) : Option X :=
  match xs with
  | [] => none
  | x :: xs => if key x = i then some x else lookup xs key i

theorem lookup_exact {X : Type} {xs : List X} {key : X → Nat} {x : X}
    (hu : (xs.map key).Nodup) (h : x ∈ xs) : lookup xs key (key x) = some x := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | hs
    · simp [lookup]
    · obtain ⟨hn,hu'⟩ := List.nodup_cons.mp hu
      have he : key a ≠ key x := by
        intro e
        exact hn (e.symm ▸ List.mem_map_of_mem hs)
      simp [lookup,he,ih hu' hs]

/- Evaluate detached syntax by consulting the separately indexed
    operands. There is no marker processing in this evaluator. -/
mutual
  def evalDetached (env : Nat → Option Tree) : Outer → Option Tree
    | .param j => some (parameter j)
    | .term f ts => (evalDetachedForest env ts).map (.node (2*f))
    | .call i args => do
      let s ← env i
      let ys ← evalDetachedArgs env args
      instantiate (fun j => (lookup ys Prod.fst j).map Prod.snd) s
  def evalDetachedForest (env : Nat → Option Tree) : List Outer → Option (List Tree)
    | [] => some []
    | t :: ts => do
      let y ← evalDetached env t
      let ys ← evalDetachedForest env ts
      return y :: ys
  def evalDetachedArgs (env : Nat → Option Tree) :
      List (Nat × Outer) → Option (List (Nat × Tree))
    | [] => some []
    | (j,t) :: ts => do
      let y ← evalDetached env t
      let ys ← evalDetachedArgs env ts
      return (j,y) :: ys
end

def expandedArgs (b : Body) : List (Nat × Tree) :=
  (arguments b).map fun jt => (jt.1, expand jt.2)

private theorem expandedArgs_exact {ranks : Nat → Option Nat} {i : Nat} {b : Body}
    (hv : localValid ranks (.call i b)) {jt : Nat × Template} (h : jt ∈ arguments b) :
    (lookup (expandedArgs b) Prod.fst jt.1).map Prod.snd = some (expand jt.2) := by
  have hn : ((expandedArgs b).map Prod.fst).Nodup := by
    simpa [expandedArgs,List.map_map,Function.comp_def] using hv.1.nodup_iff.mpr (List.nodup_range)
  have hm : (jt.1, expand jt.2) ∈ expandedArgs b :=
    List.mem_map_of_mem h
  rw [lookup_exact hn hm]
  rfl

mutual
  theorem evaluate_detach (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ t : Template, localValid ranks t →
        (∀ a ∈ operands t, env a.index = some a.tree) →
        evalDetached env (detach t) = some (expand t)
    | .param _, _, _ => rfl
    | .term f ts, hv, h => by
      simp [detach,evalDetached,expand,evaluate_detachForest ranks env ts hv.2 h]
    | .call i b, hv, h => by
      have hs : env i = some (skeleton b) := h _ List.mem_cons_self
      have ha := evaluate_detachArgs ranks env b hv.2
        (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp only [detach,evalDetached,hs,ha,Option.bind_some,expand]
      exact instantiate_skeleton _ b (fun jt hj => expandedArgs_exact hv hj)
  theorem evaluate_detachForest (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ ts : List Template, localValidForest ranks ts →
        (∀ a ∈ operandsForest ts, env a.index = some a.tree) →
        evalDetachedForest env (detachForest ts) = some (expandForest ts)
    | [], _, _ => rfl
    | t :: ts, hv, h => by
      simp [detachForest,evalDetachedForest,expandForest,
        evaluate_detach ranks env t hv.1 (fun a ha => h a (List.mem_append_left _ ha)),
        evaluate_detachForest ranks env ts hv.2 (fun a ha => h a (List.mem_append_right _ ha))]
  theorem evaluate_detachArgs (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ b : Body, localValidBody ranks b →
        (∀ a ∈ operandsArgs b, env a.index = some a.tree) →
        evalDetachedArgs env (detachArgs b) = some (expandedArgs b)
    | .slot j t,hv,h => by
      simp [detachArgs,evalDetachedArgs,expandedArgs,arguments,evaluate_detach ranks env t hv h]
    | .term f ts,hv,h => evaluate_detachArgsForest ranks env ts hv.2 h
  theorem evaluate_detachArgsForest (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ ts : List Body, localValidBodyForest ranks ts →
        (∀ a ∈ operandsArgsForest ts, env a.index = some a.tree) →
        evalDetachedArgs env (detachArgsForest ts) =
          some ((argumentsForest ts).map fun jt => (jt.1,expand jt.2))
    | [],_,_ => rfl
    | b :: bs,hv,h => by
      have hadd (x y : List (Nat × Outer)) (a c : List (Nat × Tree))
          (ha : evalDetachedArgs env x = some a) (hc : evalDetachedArgs env y = some c) :
          evalDetachedArgs env (x++y) = some (a++c) := by
        induction x generalizing a with
        | nil => cases ha; exact hc
        | cons z zs ih =>
          obtain ⟨j,t⟩ := z
          cases ht : evalDetached env t with
          | none => simp [evalDetachedArgs,ht] at ha
          | some w =>
            cases hz : evalDetachedArgs env zs with
            | none => simp [evalDetachedArgs,ht,hz] at ha
            | some ws =>
              have e : (j,w)::ws = a := by simpa [evalDetachedArgs,ht,hz] using ha
              subst a
              simp [evalDetachedArgs,ht,ih _ hz]
      have h₁ := evaluate_detachArgs ranks env b hv.1 (fun a ha => h a (List.mem_append_left _ ha))
      have h₂ := evaluate_detachArgsForest ranks env bs hv.2
        (fun a ha => h a (List.mem_append_right _ ha))
      simpa [detachArgsForest,argumentsForest,expandedArgs] using hadd _ _ _ _ h₁ h₂
end

end P11.GroundTrees.MarkerDecoder
