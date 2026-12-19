/-! A derivation-level comparison of explicit links plus exact
decompositions with fused rule tests. The native table and the
printed operator still have to be instantiated separately. -/

namespace P13.LinkDecomposition

universe u v w

variable {Name : Type u} {Value : Type v}
variable {Op : (r : Nat) → Type w}
variable {link : Name → Name → Prop}
variable {decompose : {r : Nat} → Name → Op r → (Fin r → Name) → Prop}
variable {applyOp : {r : Nat} → Op r → (Fin r → Value) → Value}

/-- Identity of names is the test with the very same observed display. -/
def CanRead (link : Name → Name → Prop) (x z : Name) : Prop :=
  x = z ∨ link x z

/-- Each deriving node is either an explicit link or a decomposition
of the exact named tuple. This includes rank-zero decompositions. -/
inductive Explicit (link : Name → Name → Prop)
    (decompose : {r : Nat} → Name → Op r → (Fin r → Name) → Prop)
    (applyOp : {r : Nat} → Op r → (Fin r → Value) → Value) :
    Name → Value → Prop
  | jump {x z v} : link x z → Explicit link decompose applyOp z v →
      Explicit link decompose applyOp x v
  | exactRule {r z} (op : Op r) (ys : Fin r → Name) (vs : Fin r → Value) :
      decompose z op ys → (∀ i, Explicit link decompose applyOp (ys i) (vs i)) →
      Explicit link decompose applyOp z (applyOp op vs)

/-- A test picks a displayed name (possibly the input name) and one
exact decomposition at that name. There is no primitive jump rule. -/
inductive Fused (link : Name → Name → Prop)
    (decompose : {r : Nat} → Name → Op r → (Fin r → Name) → Prop)
    (applyOp : {r : Nat} → Op r → (Fin r → Value) → Value) :
    Name → Value → Prop
  | tested {r x z} (op : Op r) (ys : Fin r → Name) (vs : Fin r → Value) :
      CanRead link x z → decompose z op ys →
      (∀ i, Fused link decompose applyOp (ys i) (vs i)) →
      Fused link decompose applyOp x (applyOp op vs)

theorem fused_to_explicit {x : Name} {v : Value}
    (h : Fused link decompose applyOp x v) :
    Explicit link decompose applyOp x v := by
  induction h with
  | tested op ys vs read rule _ ih =>
    rcases read with same | edge
    · cases same
      exact .exactRule op ys vs rule ih
    · exact .jump edge (.exactRule op ys vs rule ih)

/-- Each explicit jump can be represented by an exact unary identity
at its endpoint. This keeps every link in a chain separately; it
does not assume that the observed common-context relation is transitive. -/
theorem explicit_to_fused (idOp : Name → Op 1)
    (idRule : ∀ {x z}, link x z → decompose z (idOp z) (fun _ => z))
    (idEval : ∀ z v, applyOp (idOp z) (fun _ => v) = v)
    {x : Name} {v : Value} (h : Explicit link decompose applyOp x v) :
    Fused link decompose applyOp x v := by
  induction h with
  | @jump x z v edge _ ih =>
    rw [← idEval z v]
    exact .tested (idOp z) (fun _ => z) (fun _ => v) (.inr edge) (idRule edge) (fun _ => ih)
  | exactRule op ys vs rule _ ih =>
    exact .tested op ys vs (.inl rfl) rule ih

theorem same_derivations (idOp : Name → Op 1)
    (idRule : ∀ {x z}, link x z → decompose z (idOp z) (fun _ => z))
    (idEval : ∀ z v, applyOp (idOp z) (fun _ => v) = v)
    (x : Name) (v : Value) :
    Explicit link decompose applyOp x v ↔ Fused link decompose applyOp x v :=
  ⟨explicit_to_fused idOp idRule idEval, fused_to_explicit⟩

end P13.LinkDecomposition
