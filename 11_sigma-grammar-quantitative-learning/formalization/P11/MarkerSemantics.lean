import P11.MarkerDecoder

namespace P11.GroundTrees.MarkerDecoder

mutual
  def erase : Marked → Tree
    | .term f ts => .node (2*f) (eraseForest ts)
    | .param j => parameter j
    | .entry _ t => erase t
    | .exit _ _ t => erase t
  def eraseForest : List Marked → List Tree
    | [] => []
    | t :: ts => erase t :: eraseForest ts
end

mutual
  def expand : Template → Tree
    | .term f ts => .node (2*f) (expandForest ts)
    | .param i => parameter i
    | .call _ b => expandBody b
  def expandForest : List Template → List Tree
    | [] => []
    | t :: ts => expand t :: expandForest ts
  def expandBody : Body → Tree
    | .term f ts => .node (2*f) (expandBodyForest ts)
    | .slot _ t => expand t
  def expandBodyForest : List Body → List Tree
    | [] => []
    | t :: ts => expandBody t :: expandBodyForest ts
end

mutual
  theorem erase_encode : ∀ t : Template, erase (encode t) = expand t
    | .term f ts => by simp [erase,encode,expand,eraseForest_encode ts]
    | .param _ => rfl
    | .call i b => by simp [erase,encode,expand,eraseBody_encode i b]
  theorem eraseForest_encode : ∀ ts : List Template,
      eraseForest (encodeForest ts) = expandForest ts
    | [] => rfl
    | t :: ts => by simp [eraseForest,encodeForest,expandForest,erase_encode t,eraseForest_encode ts]
  theorem eraseBody_encode : ∀ i (b : Body), erase (encodeBody i b) = expandBody b
    | i, .term f ts => by simp [erase,encodeBody,expandBody,eraseBodyForest_encode i ts]
    | _, .slot _ t => by simp [encodeBody,erase,expandBody,erase_encode t]
  theorem eraseBodyForest_encode : ∀ i (ts : List Body),
      eraseForest (encodeBodyForest i ts) = expandBodyForest ts
    | _, [] => rfl
    | i, t :: ts => by simp [eraseForest,encodeBodyForest,expandBodyForest,
        eraseBody_encode i t,eraseBodyForest_encode i ts]
end

mutual
  /-- Operand tree with the exits replaced by their parameter labels. -/
  def skeleton : Body → Tree
    | .term f ts => .node (2*f) (skeletonForest ts)
    | .slot j _ => parameter j
  def skeletonForest : List Body → List Tree
    | [] => []
    | b :: bs => skeleton b :: skeletonForest bs
end

mutual
  /-- Exit payloads, not including the exits of calls inside the payloads. -/
  def arguments : Body → List (Nat × Template)
    | .term _ bs => argumentsForest bs
    | .slot j t => [(j,t)]
  def argumentsForest : List Body → List (Nat × Template)
    | [] => []
    | b :: bs => arguments b ++ argumentsForest bs
end

mutual
  theorem skeleton_hole_labels : ∀ b : Body,
      holeLabels (skeleton b) = some ((arguments b).map Prod.fst)
    | .slot j _ => by
      simp [skeleton,parameter,holeLabels,arguments]
      omega
    | .term f bs => by
      simp [skeleton,holeLabels,arguments,skeletonForest_hole_labels bs]
  theorem skeletonForest_hole_labels : ∀ bs : List Body,
      forestLabels (skeletonForest bs) = some ((argumentsForest bs).map Prod.fst)
    | [] => rfl
    | b :: bs => by simp [forestLabels,skeletonForest,argumentsForest,
        skeleton_hole_labels b,skeletonForest_hole_labels bs]
end

mutual
  /-- Substitute by parameter label; an absent slot or malformed
      odd internal node is rejected. -/
  def instantiate (env : Nat → Option Tree) : Tree → Option Tree
    | .node f ts =>
      if f % 2 = 0 then (instantiateForest env ts).map (.node f)
      else if ts.isEmpty then env (f / 2) else none
  def instantiateForest (env : Nat → Option Tree) : List Tree → Option (List Tree)
    | [] => some []
    | t :: ts => do
      let a ← instantiate env t
      let b ← instantiateForest env ts
      return a :: b
end

mutual
  theorem instantiate_skeleton (env : Nat → Option Tree) :
      ∀ b : Body, (∀ jt ∈ arguments b, env jt.1 = some (expand jt.2)) →
        instantiate env (skeleton b) = some (expandBody b)
    | .slot j t, h => by
      have hj := h (j,t) List.mem_cons_self
      have hd : (2*j+1) / 2 = j := by omega
      simp [skeleton,parameter,instantiate,expandBody,hd,hj]
    | .term f bs, h => by
      simp [skeleton,instantiate,expandBody,instantiate_skeletonForest env bs h]
  theorem instantiate_skeletonForest (env : Nat → Option Tree) :
      ∀ bs : List Body, (∀ jt ∈ argumentsForest bs, env jt.1 = some (expand jt.2)) →
        instantiateForest env (skeletonForest bs) = some (expandBodyForest bs)
    | [], _ => rfl
    | b :: bs, h => by
      have h₁ := instantiate_skeleton env b
        (fun jt hj => h jt (List.mem_append_left _ hj))
      have h₂ := instantiate_skeletonForest env bs
        (fun jt hj => h jt (List.mem_append_right _ hj))
      simp [instantiateForest,skeletonForest,expandBodyForest,h₁,h₂]
end

/-- Decode the operand values and the public template's parameter uses,
    while checking the ranked alphabet and the linearity of each slot list. -/
structure Info where
  calls : List (Nat × Nat)
  params : List Nat
  localOK : Bool

def emptyInfo : Info := ⟨[], [], true⟩
def joinInfo (a b : Info) : Info :=
  ⟨a.calls ++ b.calls, a.params ++ b.params, a.localOK && b.localOK⟩
def checkNode (ranks : Nat → Option Nat) (f arity : Nat) (a : Info) : Info :=
  { a with localOK := (ranks f == some arity) && a.localOK }

mutual
  def inspect (ranks : Nat → Option Nat) : Template → Info
    | .param j => ⟨[], [j], true⟩
    | .term f ts => checkNode ranks f ts.length (inspectForest ranks ts)
    | .call i b =>
      let a := inspectBody ranks b
      let js := (arguments b).map Prod.fst
      ⟨(i,js.length) :: a.calls, a.params, js.isPerm (List.range js.length) && a.localOK⟩
  def inspectForest (ranks : Nat → Option Nat) : List Template → Info
    | [] => emptyInfo
    | t :: ts => joinInfo (inspect ranks t) (inspectForest ranks ts)
  def inspectBody (ranks : Nat → Option Nat) : Body → Info
    | .slot _ t => inspect ranks t
    | .term f ts => checkNode ranks f ts.length (inspectBodyForest ranks ts)
  def inspectBodyForest (ranks : Nat → Option Nat) : List Body → Info
    | [] => emptyInfo
    | b :: bs => joinInfo (inspectBody ranks b) (inspectBodyForest ranks bs)
end


mutual
  def localValid (ranks : Nat → Option Nat) : Template → Prop
    | .param _ => True
    | .term f ts => ranks f = some ts.length ∧ localValidForest ranks ts
    | .call _ b =>
      let js := (arguments b).map Prod.fst
      js.Perm (List.range js.length) ∧ localValidBody ranks b
  def localValidForest (ranks : Nat → Option Nat) : List Template → Prop
    | [] => True
    | t :: ts => localValid ranks t ∧ localValidForest ranks ts
  def localValidBody (ranks : Nat → Option Nat) : Body → Prop
    | .slot _ t => localValid ranks t
    | .term f ts => ranks f = some ts.length ∧ localValidBodyForest ranks ts
  def localValidBodyForest (ranks : Nat → Option Nat) : List Body → Prop
    | [] => True
    | b :: bs => localValidBody ranks b ∧ localValidBodyForest ranks bs
end

mutual
  theorem inspect_reflect (ranks : Nat → Option Nat) :
      ∀ t : Template, (inspect ranks t).localOK = true ↔ localValid ranks t
    | .param _ => by simp [inspect,localValid]
    | .term f ts => by
      simp [inspect,checkNode,localValid,inspectForest_reflect ranks ts]
    | .call i b => by
      simp only [inspect,localValid,Bool.and_eq_true]
      exact and_congr List.isPerm_iff (inspectBody_reflect ranks b)
  theorem inspectForest_reflect (ranks : Nat → Option Nat) :
      ∀ ts : List Template, (inspectForest ranks ts).localOK = true ↔ localValidForest ranks ts
    | [] => by simp [inspectForest,emptyInfo,localValidForest]
    | t :: ts => by
      simp [inspectForest,joinInfo,localValidForest,inspect_reflect ranks t,inspectForest_reflect ranks ts]
  theorem inspectBody_reflect (ranks : Nat → Option Nat) :
      ∀ b : Body, (inspectBody ranks b).localOK = true ↔ localValidBody ranks b
    | .slot j t => by simpa [inspectBody,localValidBody] using inspect_reflect ranks t
    | .term f ts => by
      simp [inspectBody,checkNode,localValidBody,inspectBodyForest_reflect ranks ts]
  theorem inspectBodyForest_reflect (ranks : Nat → Option Nat) :
      ∀ ts : List Body, (inspectBodyForest ranks ts).localOK = true ↔ localValidBodyForest ranks ts
    | [] => by simp [inspectBodyForest,emptyInfo,localValidBodyForest]
    | b :: bs => by
      simp [inspectBodyForest,joinInfo,localValidBodyForest,inspectBody_reflect ranks b,
        inspectBodyForest_reflect ranks bs]
end

def expectedProfile (ks : List Nat) (offset : Nat := 0) : List (Nat × Nat) :=
  match ks with
  | [] => []
  | k :: ks => (offset,k) :: expectedProfile ks (offset+1)

def valid (ranks : Nat → Option Nat) (ks : List Nat) (rank : Nat) (t : Template) : Bool :=
  letI : BEq (Nat × Nat) := instBEqOfDecidableEq
  let a := inspect ranks t
  a.localOK && a.calls.isPerm (expectedProfile ks) && a.params.isPerm (List.range rank)

def decode (ranks : Nat → Option Nat) (ks : List Nat) (rank : Nat) (s : Marked) : Option Template :=
  (parse s).bind fun t => if valid ranks ks rank t then some t else none

theorem decode_spec (ranks : Nat → Option Nat) (ks : List Nat) (rank : Nat)
    (s : Marked) (t : Template) :
    decode ranks ks rank s = some t ↔ encode t = s ∧ valid ranks ks rank t = true := by
  constructor
  · intro h
    unfold decode at h
    cases hp : parse s with
    | none => simp [hp] at h
    | some u =>
      by_cases hv : valid ranks ks rank u = true
      · have he : u = t := by simpa [hp,hv] using h
        subst u
        exact ⟨(parse_iff _ _).mp hp,hv⟩
      · simp [hp,hv] at h
  · rintro ⟨h,hv⟩
    simp [decode,← h,parse_encode,hv]

theorem decoded_expansion {ranks : Nat → Option Nat} {ks : List Nat} {rank : Nat}
    {s : Marked} {t : Template} (h : decode ranks ks rank s = some t) :
    expand t = erase s := by
  rw [← ((decode_spec _ _ _ _ _).mp h).1,erase_encode]

theorem valid_profile_spec (ranks : Nat → Option Nat) (ks : List Nat) (rank : Nat) (t : Template) :
    valid ranks ks rank t = true ↔
      localValid ranks t ∧
      (inspect ranks t).calls.Perm (expectedProfile ks) ∧
      (inspect ranks t).params.Perm (List.range rank) := by
  simp only [valid,Bool.and_eq_true,and_assoc]
  exact and_congr (inspect_reflect ranks t) (and_congr List.isPerm_iff List.isPerm_iff)

end P11.GroundTrees.MarkerDecoder
