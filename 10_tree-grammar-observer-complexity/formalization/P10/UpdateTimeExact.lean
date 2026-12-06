import P10.CompiledCertificates

namespace P10.Reconstruction

/-- Exact grammar and a work bound for one update, from ordinary input
trees. Codes need only be injective and fit the fixed size allowance.
The observer operation is a fixed table on the coded ranked signature. -/
theorem updateTime_exact {S : Signature.{0}} {A : Type}
    (a : Algebra S A) (D : List (Term S)) (r c : Nat)
    (label : S.Symbol → Nat) (hl : Function.Injective label) (lb : ∀ x, label x ≤ c)
    (rank : ∀ x, S.arity x ≤ r) (rankCode : ∀ x, S.arity x ≤ c)
    (observerId : A → Nat) (ho : Function.Injective observerId) (ob : ∀ x, observerId x ≤ c)
    (observe : Nat → List Nat → Nat)
    (table : ∀ f (v : Fin (S.arity f) → A),
      observe (label f) (List.ofFn (observerId ∘ v)) = observerId (a.op f v)) :
    let n := (D.map Term.nodes).sum
    let G := grammar a (fun t => t ∈ D)
    ∃ out : FlatLearnerOutput n,
      runTreeLearnerChecked label D observe r c = some out ∧
      out.rules.length = n ∧ G.ruleCount ≤ n ∧
      checkedCompilerWork (emitForest label D) + out.wordWork ≤
        (58+100*(1+keyWordWidth c))*(r+1)*n*keyWordWidth n ∧
      ∃ decode : Fin n → State a (fun t => t ∈ D),
        (∀ i : Fin n, out.classOfOccurrence[i.val]?.map decode = some (cls a (CompiledReference.occurrence i).subterm)) ∧
        (∀ i j : Fin n, ∀ x y,
          out.classOfOccurrence[i.val]? = some x → out.classOfOccurrence[j.val]? = some y →
          decode x = decode y → x = y) ∧
        (∀ q, (∃ k ∈ out.starts, decode k = q) ↔ G.start q) ∧
        (∀ q f (qs : Fin (S.arity f) → State a (fun t => t ∈ D)),
          (∃ p ∈ out.rules, decode p.parentClass = q ∧ p.symbol = label f ∧
            p.childClasses.map decode = List.ofFn qs) ↔ G.rule q f qs) := by
  dsimp only
  let n := (D.map Term.nodes).sum
  obtain ⟨F,hF,R⟩ := compileFlatSample_reference label D
  have hsize : F.toArray.size = n := F.size_toArray
  have hrun : runTreeLearnerChecked label D observe r c = some (runCertifiedFlatLearner F observe r (n+c)) := by
    unfold runTreeLearnerChecked
    rw [hF]
    change some (runCertifiedFlatLearner F observe r (F.toArray.size+c)) = _
    rw [hsize]
  let sub := R.subtrees
  have hlab (i : Fin n) : (F.node i).symbol ≤ c := by
    rw [sub.symbolStored]
    exact lb _
  have hrank : F.rankBound r := by
    intro i
    rw [sub.childrenStored,List.length_ofFn]
    exact rank _
  have hslot (i p : Fin n) (s : Nat) (h : (F.node i).parent = some (p,s)) : s ≤ n+c := by
    obtain ⟨j,_,hj⟩ := (R.parent_iff_child i p s).mp h
    rw [← hj]
    exact j.isLt.le.trans ((rankCode _).trans (Nat.le_add_left _ _))
  obtain ⟨ext,hi,ctx,hctx⟩ := R.parentData.internedContexts hl c R.childOrder hlab
  have hc (i : Fin n) : ctx.value i = (CompiledReference.occurrence i).val.1 := by
    rw [hctx]
    rfl
  obtain ⟨decode,hdecode,hdecInj,hstarts,hrules⟩ :=
    runCertifiedFlatLearner_output_exact a F label hl ext hi observerId ho observe table
      CompiledReference.occurrence (CompiledReference.occurrence_surjective D)
      r c sub R.childOrder hlab hslot ctx (fun _ => rfl) hc ob
  refine ⟨_,hrun,runCertifiedFlatLearner_ruleCount F observe r _,grammar_ruleCount_le_sampleRows a D,
    ?_,decode,?_,?_,hstarts,hrules⟩
  · have wpos : 1 ≤ keyWordWidth n := by simp [keyWordWidth]
    have h₁ := compileFlatSample_work label D
    have h₂ := runCertifiedFlatLearner_standard_work F observe r c hrank
    have aux : 58*n ≤ 58*(r+1)*n*keyWordWidth n := by
      calc
        _ = (58*n)*1 := by simp
        _ ≤ (58*n)*keyWordWidth n := Nat.mul_le_mul_left _ wpos
        _ ≤ _ := by
          have hrl : 1 ≤ r+1 := by omega
          have ht := Nat.mul_le_mul_left (58*n) hrl
          have k := Nat.mul_le_mul_right (keyWordWidth n) ht
          simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using k
    change checkedCompilerWork (emitForest label D) +
      (runCertifiedFlatLearner F observe r (n+c)).wordWork ≤ _
    exact (Nat.add_le_add (h₁.trans aux) h₂).trans (by rw [Nat.add_mul,Nat.add_mul,Nat.add_mul])
  · intro i
    rw [runCertifiedFlatLearner_classes]
    have hi : i.val < (List.ofFn (certifiedClass F observe (n+c))).length := by simp
    rw [List.getElem?_eq_getElem hi,List.getElem_ofFn]
    exact congrArg some (hdecode i)
  · intro i j x y hi hj hxy
    rw [runCertifiedFlatLearner_classes] at hi hj
    rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn] at hi hj
    cases Option.some.inj hi
    cases Option.some.inj hj
    exact hdecInj i j hxy

end P10.Reconstruction
