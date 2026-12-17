import P11.InlineMultiplicity

namespace P11.GroundTrees.MarkerDecoder

universe u
variable {k : Nat} {ranks : Nat → Option Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → LegalValue ranks i.val → B i}

theorem credited_step {f : LegalOp ranks h} (l : Fin f.arity)
    (siblings : (j : Fin f.arity) → j ≠ l → LegalValue ranks (f.arg j).val)
    (inner : Outer) (ks : List Nat) (off : Nat) :
    creditedCalls (LegalOp.stepCodes l siblings inner) (expectedProfile ks off) =
      if off ≤ l.val ∧ l.val < off + ks.length then callCount inner else 0 := by
  induction ks generalizing off with
  | nil => rw [if_neg (by simp)]; rfl
  | cons a as ih =>
    have hc (i : Nat) : ((LegalOp.stepCodes l siblings inner i).elim 0 callCount) =
        if i = l.val then callCount inner else 0 := by
      by_cases he : i = l.val
      · subst i
        simp [LegalOp.stepCodes,l.isLt]
      · by_cases hl : i < f.arity
        · have ne : (⟨i,hl⟩ : Fin f.arity) ≠ l := fun e => he (congrArg Fin.val e)
          simp [LegalOp.stepCodes,hl,he,ne,callCount,quote_no_calls]
        · simp [LegalOp.stepCodes,hl,he]
    simp only [expectedProfile,creditedCalls,List.map_cons,List.sum_cons,List.length_cons]
    change ((LegalOp.stepCodes l siblings inner off).elim 0 callCount) +
      creditedCalls (LegalOp.stepCodes l siblings inner) (expectedProfile as (off+1)) = _
    rw [hc,ih]
    by_cases e : off = l.val
    · have h₁ : ¬ (off+1 ≤ l.val ∧ l.val < off+1+as.length) := by omega
      have h₂ : off ≤ l.val ∧ l.val < off+(as.length+1) := by omega
      simp [e,h₁,h₂]
    · have h' : (off+1 ≤ l.val ∧ l.val < off+1+as.length) ↔
          (off ≤ l.val ∧ l.val < off+(as.length+1)) := by omega
      simp [e,h']

private theorem formalArgs_no_calls : ∀ is : List Nat,
    (sourceArgsInfo (is.map fun i => (i,Outer.param i))).calls = []
  | [] => rfl
  | _::is => by simp [sourceArgsInfo,joinInfo,sourceInfo,formalArgs_no_calls is]

private theorem flatten_one_call {ops : Set (LegalOp ranks h)}
    (S : ∀ f ∈ ops, LegalOp.Source f)
    {i out : Fin (k+1)} {c : LegalValue ranks i.val → LegalValue ranks out.val}
    (hc : LinearContext ops i out c) (witness : LegalValue ranks i.val) :
    ∃ p : Outer, callCount p = 1 ∧ ∀ x : LegalValue ranks i.val,
      SourceReady ranks (unaryInput x.val) p ∧
      evalDetached (unaryInput x.val) p = some (c x).val.val := by
  induction hc with
  | hole i => exact ⟨identitySource i.val,by simp [callCount,identitySource,sourceInfo,formalArgs,formalArgs_no_calls],identitySource_correct⟩
  | @step f hf l siblings hs i c hc ih =>
    obtain ⟨inner,hi,H⟩ := ih witness
    let P := S f hf
    let rho := LegalOp.stepCodes l siblings inner
    have envOK (x : LegalValue ranks i.val) :
        ∀ j p, rho j = some p → SourceReady ranks (unaryInput x.val) p :=
      LegalOp.stepCodes_ready l siblings (H x).1
    have envEq (x : LegalValue ranks i.val) :
        symbolicInput (unaryInput x.val) rho = LegalOp.input f (splice l siblings (c x)) :=
      LegalOp.stepCodes_value l siblings (c x) (H x).2
    have ready (x : LegalValue ranks i.val) :
        SourceReady ranks (symbolicInput (unaryInput x.val) rho) P.outer := by
      rw [envEq x]
      exact LegalOp.ready_of_shape f _ _ P.shape
    have evalParent (x : LegalValue ranks i.val) :
        evalDetached (symbolicInput (unaryInput x.val) rho) P.outer =
          some (f.eval (splice l siblings (c x))).val.val := by
      rw [envEq x]
      exact P.correct _
    obtain ⟨p,hp,_⟩ := inlineSymbolic_eval ranks _ rho (envOK witness) _ _ (evalParent witness)
    refine ⟨p,?_,fun x => ⟨inline_ready ranks _ rho (envOK x) P.outer p (ready x) hp,
      inline_agrees_all ranks rho hp _ (envOK x) (evalParent x)⟩⟩
    rw [inline_count ranks _ rho (envOK witness) P.outer p (ready witness) hp]
    have eq : creditedCalls rho (sourceInfo P.outer).calls =
        creditedCalls rho (expectedProfile (LegalOp.profile f)) := (P.calls.map _).sum_eq
    rw [eq,credited_step l siblings inner (LegalOp.profile f) 0]
    simpa [LegalOp.profile,l.isLt] using hi

/-- A complete unary source certificate: globally linear occurrence
    profile, source readiness and extensional agreement. -/
theorem linear_flatten_unary {ops : Set (LegalOp ranks h)}
    (S : ∀ f ∈ ops, LegalOp.Source f)
    {i out : Fin (k+1)} {c : LegalValue ranks i.val → LegalValue ranks out.val}
    (hc : LinearContext ops i out c) (w : LegalValue ranks i.val) :
    Nonempty (LegalUnarySource ranks c) := by
  obtain ⟨p,hp,H⟩ := flatten_one_call S hc w
  have hcalls : (sourceInfo p).calls = [(0,i.val)] := by
    have hlen : (sourceInfo p).calls.length = 1 := hp
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hlen
    have eq := ready_unary_slot w (H w).1 a (by simp [ha])
    simpa [eq] using ha
  exact ⟨⟨p,fun x => (H x).1,
    hcalls ▸ List.Perm.refl _,evaluated_params (H w).1 (H w).2 (c w).val.property,
    fun x => (H x).2⟩⟩

theorem linear_context_recovered {ops : Set (LegalOp ranks h)}
    (S : ∀ f ∈ ops, LegalOp.Source f)
    {i out : Fin (k+1)} {c : LegalValue ranks i.val → LegalValue ranks out.val}
    (hc : LinearContext ops i out c) (x : LegalValue ranks i.val) :
    ∃ p : LegalUnarySource ranks c, ∃ t ∈ recoveredTemplates ranks [i.val] out.val (c x).val.val,
      normalOuter (detach t) = normalOuter p.outer := by
  obtain ⟨p⟩ := linear_flatten_unary S hc x
  obtain ⟨t,ht,he⟩ := p.recover x
  exact ⟨p,t,ht,he⟩

end P11.GroundTrees.MarkerDecoder
