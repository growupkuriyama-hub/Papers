import P11.SortedMarkerFactors

namespace P11.GroundTrees.MarkerDecoder

universe u v

private theorem lookup_sound {X : Type} {xs : List X} {key : X → Nat} {i : Nat} {a : X}
    (h : lookup xs key i = some a) : a ∈ xs ∧ key a = i := by
  induction xs with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    by_cases he : key x = i
    · have hx : x = a := by simpa [lookup,he] using h
      subst a
      exact ⟨List.mem_cons_self,he⟩
    · have hh := ih (by simpa [lookup,he] using h)
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩

theorem operandEnv_none {ranks : Nat → Option Nat} {ks : List Nat} {j i : Nat}
    {t : Template} (hv : valid ranks ks j t = true) (hi : ¬ i < ks.length) :
    operandEnv t i = none := by
  unfold operandEnv
  cases h : lookup (operands t) Operand.index i with
  | none => rfl
  | some a =>
    obtain ⟨hm,he⟩ := lookup_sound h
    exact False.elim (hi (he ▸ operand_index_bounded hv hm))

variable {k : Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → RankValue i.val → B i}

/-- Bounded parameter sorts are genuine indices of the grammar's universe.
    The observer h and its preservation fields belong to the existing
    TypedOp interface, independently of the marker code. -/
abbrev RankedOp (h : (i : Fin (k+1)) → RankValue i.val → B i) :=
  TypedOp (fun i => RankValue i.val) B h

namespace RankedOp

def profile (f : RankedOp h) : List Nat := List.ofFn fun i => (f.arg i).val

@[simp] theorem profile_length (f : RankedOp h) : f.profile.length = f.arity :=
  List.length_ofFn

def inputEnv (f : RankedOp h) (xs : (i : Fin f.arity) → RankValue (f.arg i).val)
    (i : Nat) : Option Tree :=
  if hi : i < f.arity then some (xs ⟨i,hi⟩).val else none

/-- A presentation of an existing typed operation by ordinary detached
    template.outer_eq, with a semantic agreement certificate. -/
structure Presentation (f : RankedOp h) where
  outer : Outer
  correct : ∀ xs, evalDetached (f.inputEnv xs) outer = some (f.eval xs).val

/-- Match the detached rule and the indexed tuple, not just its expansion.
    This is independent of the marker-allocation enumeration. -/
structure Encodes (f : RankedOp h) (ranks : Nat → Option Nat)
    (p : f.Presentation) (xs : (i : Fin f.arity) → RankValue (f.arg i).val)
    (t : Template) : Prop where
  wellRanked : valid ranks f.profile f.out.val t = true
  outer_eq : detach t = p.outer
  inputs : ∀ i : Fin f.arity, operandEnv t i.val = some (xs i).val

theorem encodes_evaluates {f : RankedOp h} {ranks : Nat → Option Nat}
    {p : f.Presentation} {xs : (i : Fin f.arity) → RankValue (f.arg i).val}
    {t : Template} (e : f.Encodes ranks p xs t) : expand t = (f.eval xs).val := by
  have he : operandEnv t = f.inputEnv xs := by
    funext i
    by_cases hi : i < f.arity
    · rw [inputEnv,dif_pos hi]
      exact e.inputs ⟨i,hi⟩
    · rw [inputEnv,dif_neg hi]
      exact operandEnv_none e.wellRanked (by simpa using hi)
  have ht := eval_operands e.wellRanked
  rw [he,e.outer_eq,p.correct xs] at ht
  exact (Option.some.inj ht).symm

/-- A supplied syntactic representation of a concrete application is
    recovered by exhaustive search with its operand indices intact. -/
theorem encodes_recovered {f : RankedOp h} {ranks : Nat → Option Nat}
    {p : f.Presentation} {xs : (i : Fin f.arity) → RankValue (f.arg i).val}
    {t : Template} (e : f.Encodes ranks p xs t) :
    t ∈ recoveredTemplates ranks f.profile f.out.val (f.eval xs).val := by
  rw [← encodes_evaluates e]
  exact recoveredTemplates_complete e.wellRanked

end RankedOp

variable {N : Fin (k+1) → Type v} {obs : Fin (k+1)}

/-- At a grammar rule, the certificate is checked at the actual operand
    sorts of the rule; the independently derived children then give an
    actual Grammar.Derives conclusion, not just equality of raw trees. -/
theorem derives_of_marker {G : Grammar h N obs} {r : Rule h N} (hr : r ∈ G.rules)
    {ranks : Nat → Option Nat} {p : RankedOp.Presentation r.op}
    {xs : (i : Fin r.op.arity) → RankValue (r.op.arg i).val}
    {t : Template} (e : RankedOp.Encodes r.op ranks p xs t)
    (children : ∀ i, G.Derives _ (r.rhs i) (xs i)) :
    G.Derives _ r.lhs (⟨expand t,result_rank e.wellRanked⟩ : RankValue r.op.out.val) := by
  have he : (⟨expand t,result_rank e.wellRanked⟩ : RankValue r.op.out.val) =
      r.op.eval xs := Subtype.ext (RankedOp.encodes_evaluates e)
  rw [he]
  exact Grammar.Derives.step (G := G) r hr xs children

end P11.GroundTrees.MarkerDecoder
