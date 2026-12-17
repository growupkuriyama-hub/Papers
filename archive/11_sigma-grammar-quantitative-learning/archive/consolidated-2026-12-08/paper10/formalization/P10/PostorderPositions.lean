import P10.CertifiedFlatOutput
import Mathlib.Algebra.BigOperators.Fin

namespace P10.Reconstruction
open scoped BigOperators

/-- Positions distinguish occurrences of identical subtrees. A position is
either the root or a child-slot followed by a position in that child. -/
def TermPosition {S : Signature.{0}} : Term S → Type
  | .node _ cs => ((j : Fin _) × TermPosition (cs j)) ⊕ Unit

def TermPosition.root {S : Signature.{0}} (t : Term S) : TermPosition t :=
  match t with | .node _ _ => .inr ()

def TermPosition.value {S : Signature.{0}} (t : Term S) : TermPosition t → Term S :=
  match t with
  | .node f cs => fun p =>
    match p with
    | .inl ⟨j,k⟩ => value (cs j) k
    | .inr () => .node f cs
termination_by structural t

def TermPosition.context {S : Signature.{0}} (t : Term S) : TermPosition t → Context S :=
  match t with
  | .node f cs => fun p =>
    match p with
    | .inl ⟨j,k⟩ => .step f j (fun l _ => cs l) (context (cs j) k)
    | .inr () => .hole
termination_by structural t

@[simp] theorem TermPosition.value_inl {S : Signature.{0}} {f : S.Symbol}
    {cs : Fin (S.arity f) → Term S} (j : Fin (S.arity f)) (p : TermPosition (cs j)) :
    value (.node f cs) (.inl ⟨j,p⟩) = value (cs j) p := by rw [value]

@[simp] theorem TermPosition.value_inr {S : Signature.{0}} {f : S.Symbol}
    {cs : Fin (S.arity f) → Term S} :
    value (.node f cs) (.inr ()) = .node f cs := by rw [value]

@[simp] theorem TermPosition.context_inl {S : Signature.{0}} {f : S.Symbol}
    {cs : Fin (S.arity f) → Term S} (j : Fin (S.arity f)) (p : TermPosition (cs j)) :
    context (.node f cs) (.inl ⟨j,p⟩) = .step f j (fun l _ => cs l) (context (cs j) p) := by
  rw [context]

@[simp] theorem TermPosition.context_inr {S : Signature.{0}} {f : S.Symbol}
    {cs : Fin (S.arity f) → Term S} :
    context (.node f cs) (.inr ()) = .hole := by rw [context]

theorem TermPosition.fill_value {S : Signature.{0}} (t : Term S) (p : TermPosition t) :
    (context t p).fill (value t p) = t := by
  induction t with
  | node f cs ih =>
    rcases p with ⟨j,k⟩ | u
    · simpa only [context_inl,value_inl] using
        Context.step_fill_child f cs j (context (cs j) k) (value (cs j) k) (ih j k)
    · cases u; simp [Context.fill]

theorem TermPosition.covers {S : Signature.{0}} (c : Context S) (t : Term S) :
    ∃ p : TermPosition (c.fill t), context (c.fill t) p = c ∧ value (c.fill t) p = t := by
  induction c with
  | hole => cases t; exact ⟨.inr (),context_inr,value_inr⟩
  | step f j side d ih =>
    let cs : Fin (S.arity f) → Term S := fun i => if h : i = j then d.fill t else side i h
    obtain ⟨p,hc,ht⟩ := ih
    have hj : cs j = d.fill t := by simp [cs]
    let k : TermPosition (cs j) := hj.symm ▸ p
    have hv : value (cs j) k = t := by
      have aux (x y : Term S) (h : x = y) (u : TermPosition y) :
          value x (h.symm ▸ u) = value y u := by cases h; rfl
      exact (aux _ _ hj p).trans ht
    have hx : context (cs j) k = d := by
      have aux (x y : Term S) (h : x = y) (u : TermPosition y) :
          context x (h.symm ▸ u) = context y u := by cases h; rfl
      exact (aux _ _ hj p).trans hc
    change ∃ p : TermPosition (.node f cs), context (.node f cs) p = .step f j side d ∧
      value (.node f cs) p = t
    refine ⟨.inl ⟨j,k⟩,?_,(value_inl j k).trans hv⟩
    rw [context_inl,hx]
    congr 1
    funext i hi
    simp [cs,hi]

theorem TermPosition.sum_nodes {S : Signature.{0}} (f : S.Symbol)
    (cs : Fin (S.arity f) → Term S) :
    (∑ i, (cs i).nodes) + 1 = (Term.node f cs).nodes := by
  simp [Term.nodes,List.sum_ofFn,Nat.add_comm]

/-- Postorder address space: each child occupies a disjoint contiguous
block, and the root is the final slot. This equivalence is a reference
layout, not the implementation of a linear-time traversal. -/
noncomputable def TermPosition.number {S : Signature.{0}} (t : Term S) :
    TermPosition t ≃ Fin t.nodes :=
  match t with
  | .node f cs =>
    (Equiv.sumCongr ((Equiv.sigmaCongrRight fun i => number (cs i)).trans finSigmaFinEquiv)
      ((Equiv.ofUnique Unit (Fin 1)))).trans
      (finSumFinEquiv.trans (finCongr (TermPosition.sum_nodes f cs)))

theorem TermPosition.number_root {S : Signature.{0}} (t : Term S) :
    (number t (root t)).val + 1 = t.nodes := by
  cases t with
  | node f cs =>
    rw [number]
    change (∑ i, (cs i).nodes) + 0 + 1 = _
    simpa only [Nat.add_zero] using sum_nodes f cs

theorem TermPosition.number_child_offset {S : Signature.{0}} {f : S.Symbol}
    {cs : Fin (S.arity f) → Term S} (j : Fin (S.arity f)) (p : TermPosition (cs j)) :
    (number (.node f cs) (.inl ⟨j,p⟩)).val =
      (∑ i : Fin j.val, (cs (Fin.castLE j.isLt.le i)).nodes) + (number (cs j) p).val := by
  rw [number]
  change (@finSigmaFinEquiv _ (fun i => (cs i).nodes) ⟨j,number (cs j) p⟩).val = _
  exact finSigmaFinEquiv_apply _

def TermPosition.directChildren {S : Signature.{0}} (t : Term S) :
    TermPosition t → List (TermPosition t) :=
  match t with
  | .node _ cs => fun p =>
    match p with
    | .inl ⟨j,k⟩ => (directChildren (cs j) k).map (fun u => .inl ⟨j,u⟩)
    | .inr () => List.ofFn (fun j => .inl ⟨j,root (cs j)⟩)
termination_by structural t

theorem TermPosition.number_child_lt {S : Signature.{0}} (t : Term S) (p q : TermPosition t)
    (hq : q ∈ directChildren t p) : number t q < number t p := by
  induction t with
  | node f cs ih =>
    rcases p with ⟨i,k⟩ | u
    · rw [directChildren] at hq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
      change (number (.node f cs) (.inl ⟨i,u⟩)).val <
        (number (.node f cs) (.inl ⟨i,k⟩)).val
      rw [number_child_offset,number_child_offset]
      exact Nat.add_lt_add_left (ih i k u hu) _
    · cases u
      rw [directChildren] at hq
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
      have hr := (number_root (.node f cs)).trans (sum_nodes f cs).symm
      have h : (number (.node f cs) (.inl ⟨j,root (cs j)⟩)).val <
          ∑ i, (cs i).nodes := by
        rw [number_child_offset]
        have ht := (@finSigmaFinEquiv _ (fun i => (cs i).nodes)
          ⟨j,number (cs j) (root (cs j))⟩).isLt
        rw [finSigmaFinEquiv_apply] at ht
        exact ht
      change (number (.node f cs) (.inl ⟨j,root (cs j)⟩)).val <
        (number (.node f cs) (root (.node f cs))).val
      omega

/-- The forest address distinguishes sample indices as well as positions.
Repeated samples therefore contribute their full number of occurrences. -/
abbrev ForestPosition {S : Signature.{0}} (D : List (Term S)) :=
  Σ i : Fin D.length, TermPosition D[i.val]

theorem sum_get_nodes {S : Signature.{0}} (D : List (Term S)) :
    (∑ i : Fin D.length, (D[i.val]).nodes) = (D.map Term.nodes).sum := by
  rw [← List.sum_ofFn,List.ofFn_getElem_eq_map]

noncomputable def forestNumber {S : Signature.{0}} (D : List (Term S)) :
    ForestPosition D ≃ Fin (D.map Term.nodes).sum :=
  (Equiv.sigmaCongrRight (fun i : Fin D.length => TermPosition.number D[i.val])).trans
    (finSigmaFinEquiv.trans (finCongr (sum_get_nodes D)))

def forestOccurrence {S : Signature.{0}} (D : List (Term S)) (p : ForestPosition D) :
    OccurrenceRow D :=
  let t := D[p.1.val]
  let c := TermPosition.context t p.2
  let u := TermPosition.value t p.2
  ⟨(c,u),(mem_sampleRows D u c).mpr
    (by rw [TermPosition.fill_value]; exact List.getElem_mem _)⟩

theorem forestOccurrence_surjective {S : Signature.{0}} (D : List (Term S)) :
    Function.Surjective (forestOccurrence D) := by
  rintro ⟨⟨c,t⟩,h⟩
  obtain ⟨i,hi,hv⟩ := List.mem_iff_getElem.mp ((mem_sampleRows D t c).mp h)
  obtain ⟨p,hc,ht⟩ := TermPosition.covers c t
  let j : Fin D.length := ⟨i,hi⟩
  have he : D[j.val] = c.fill t := hv
  generalize hD : D[j.val] = u
  have hu : u = c.fill t := hD.symm.trans he
  subst u
  let w : ForestPosition D := ⟨j,he.symm ▸ p⟩
  refine ⟨w,Subtype.ext ?_⟩
  have aux (x y : Term S) (hxy : x = y) (v : TermPosition y) :
      (TermPosition.context x (hxy.symm ▸ v),TermPosition.value x (hxy.symm ▸ v)) =
        (TermPosition.context y v,TermPosition.value y v) := by cases hxy; rfl
  exact (aux _ _ he p).trans (Prod.ext hc ht)

end P10.Reconstruction
