import P11.QuoteContext

namespace P11.GroundTrees.MarkerDecoder

universe u
variable {k : Nat} {ranks : Nat → Option Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → LegalValue ranks i.val → B i}

namespace LegalOp

def stepCodes {f : LegalOp ranks h} (l : Fin f.arity)
    (siblings : (j : Fin f.arity) → j ≠ l → LegalValue ranks (f.arg j).val)
    (inner : Outer) (i : Nat) : Option Outer :=
  if hi : i < f.arity then
    if e : (⟨i,hi⟩ : Fin f.arity) = l then some inner
    else some (quoteTree (siblings ⟨i,hi⟩ e).val.val)
  else none

theorem stepCodes_ready {f : LegalOp ranks h} (l : Fin f.arity)
    (siblings : (j : Fin f.arity) → j ≠ l → LegalValue ranks (f.arg j).val)
    {env : Nat → Option Tree} {inner : Outer} (hr : SourceReady ranks env inner) :
    ∀ i p, stepCodes l siblings inner i = some p → SourceReady ranks env p := by
  intro i p hp
  by_cases hi : i < f.arity
  · by_cases he : (⟨i,hi⟩ : Fin f.arity) = l
    · have e : inner = p := by simpa [stepCodes,hi,he] using hp
      exact e ▸ hr
    · have e : quoteTree (siblings ⟨i,hi⟩ he).val.val = p := by simpa [stepCodes,hi,he] using hp
      exact e ▸ (quote_ok ranks env _ (siblings ⟨i,hi⟩ he).property).1
  · simp [stepCodes,hi] at hp

theorem stepCodes_value {f : LegalOp ranks h} (l : Fin f.arity)
    (siblings : (j : Fin f.arity) → j ≠ l → LegalValue ranks (f.arg j).val)
    {env : Nat → Option Tree} {inner : Outer} (x : LegalValue ranks (f.arg l).val)
    (he : evalDetached env inner = some x.val.val) :
    symbolicInput env (stepCodes l siblings inner) = LegalOp.input f (splice l siblings x) := by
  funext i
  by_cases hi : i < f.arity
  · by_cases eq : (⟨i,hi⟩ : Fin f.arity) = l
    · simp only [symbolicInput,stepCodes,input,dif_pos hi,dif_pos eq,Option.bind_some]
      subst l
      simpa using he
    · have hx := (quote_ok ranks env _ (siblings ⟨i,hi⟩ eq).property).2
      simp [symbolicInput,stepCodes,input,hi,eq,splice_other, hx]
  · simp [symbolicInput,stepCodes,input,hi]

end LegalOp

/-- Semantic flattening of an arbitrarily deep sorted one-hole term.
    The syntax is chosen once; it does not depend on which input is later
    evaluated. An initial witness is used only to show the partial
    symbolic compiler succeeds, not to establish functional equality. -/
theorem linear_flatten_eval {ops : Set (LegalOp ranks h)}
    (S : ∀ f ∈ ops, LegalOp.Source f)
    {i out : Fin (k+1)} {c : LegalValue ranks i.val → LegalValue ranks out.val}
    (hc : LinearContext ops i out c) (witness : LegalValue ranks i.val) :
    ∃ p : Outer, ∀ x : LegalValue ranks i.val,
      SourceReady ranks (unaryInput x.val) p ∧
      evalDetached (unaryInput x.val) p = some (c x).val.val := by
  induction hc with
  | hole i => exact ⟨identitySource i.val,identitySource_correct⟩
  | @step f hf l siblings hs i c hc ih =>
    obtain ⟨inner,H⟩ := ih witness
    let P := S f hf
    let rho := LegalOp.stepCodes l siblings inner
    have envOK (x : LegalValue ranks i.val) :
        ∀ j p, rho j = some p → SourceReady ranks (unaryInput x.val) p :=
      LegalOp.stepCodes_ready l siblings (H x).1
    have envEq (x : LegalValue ranks i.val) :
        symbolicInput (unaryInput x.val) rho = LegalOp.input f (splice l siblings (c x)) :=
      LegalOp.stepCodes_value l siblings (c x) (H x).2
    have evalParent (x : LegalValue ranks i.val) :
        evalDetached (symbolicInput (unaryInput x.val) rho) P.outer =
          some (f.eval (splice l siblings (c x))).val.val := by
      rw [envEq x]
      exact P.correct _
    obtain ⟨p,hp,_⟩ := inlineSymbolic_eval ranks _ rho (envOK witness) _ _ (evalParent witness)
    refine ⟨p,fun x => ⟨?_,inline_agrees_all ranks rho hp _ (envOK x) (evalParent x)⟩⟩
    apply inline_ready ranks _ rho (envOK x) P.outer p _ hp
    rw [envEq x]
    exact LegalOp.ready_of_shape f _ _ P.shape

end P11.GroundTrees.MarkerDecoder
