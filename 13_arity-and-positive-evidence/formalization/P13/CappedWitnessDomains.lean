import P13.CappedNativeContext
import P13.CappedUnaryAdapter
import P13.NativeReducedCharacter
import P13.NativeCappedOperator

/-! Ordinary characteristic witnesses for a singleton-block grammar
lie in the exact capped product domain after local names and context
pieces are normalized, before whole-sentence normalization. -/
namespace P13.MCFG.CappedWitnessDomains

open P11.FixedTyping P13.Lower P13.Completion P13.Collect P13.TupleContext
open P13.MCFG.TupleLearning.NativeLearner P13.NativeCappedOperator
open P13.CappedDisplayBound P13.MCFG.CappedNativeFactorCount P13.NativeCappedBasis
open CappedUnaryAdapter
variable {A S N : Type} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S] [Fintype N]
variable {G : CountedMCFG A N} {f h τ U : ℕ} {s : PosWord A →ₙ* S}

private def identity (d : ℕ) : Rule A d (arity d) where
  body j := [Sum.inr (slot j)]
  positive _ := by simp
  linear := by
    have hl : (List.ofFn fun j : Fin d => [(Sum.inr (slot j) : Symbol A (arity d))]).flatten =
        List.ofFn fun j : Fin d => (Sum.inr (slot j) : Symbol A (arity d)) := by
      change (List.ofFn ((fun a => [a]) ∘ fun j : Fin d => (Sum.inr (slot j) : Symbol A (arity d)))).flatten = _
      rw [←List.map_ofFn]
      generalize (List.ofFn fun j : Fin d => (Sum.inr (slot j) : Symbol A (arity d))) = xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hl]
    have hr : readVars (List.ofFn fun j : Fin d => (Sum.inr (slot j) : Symbol A (arity d))) =
        List.ofFn (slot (d:=d)) := by
      change readVars (List.ofFn (Sum.inr ∘ slot)) = _
      rw [←List.map_ofFn]
      generalize (List.ofFn (slot (d:=d))) = xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [readVars,ih]
    rw [hr]
    simpa only [enumerate,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
      List.append_nil] using (List.Perm.refl (List.ofFn (slot (d:=d))))

omit [Fintype A] [DecidableEq A] in
private theorem identity_eval {d : ℕ} (x : Tuple A d) :
    (identity d).eval (fun _ => x) = x := by
  funext j
  apply Subtype.ext
  change spell (fun _ => x) [Sum.inr (slot j)] = _
  simp [spell,Symbol.render,slot]

omit [Fintype N] in
private theorem normalizedParts (P : TargetNames s G τ U) (ha : Admitted s G τ f h)
    (hfh : f ≤ h) (hTwo : 2 ≤ h) (Reg : RegularExpression A)
    (hMap : InNormalRange s {w : Word A | w.toList ∈ Reg.matches'}) (X : N) :
    let E := (P.reduced ha.2.1 hfh ha.2.2.2.2.2 hTwo).context X
    fullFactor Reg E.left.toList ∧ fullFactor Reg E.right.toList ∧
      ∀ i, fullFactor Reg (E.gaps i).val.toList :=
  ⟨.inl (hMap _), .inl (hMap _), fun _ => .inl (hMap _)⟩

theorem witness_domain (P : TargetNames s G τ U) (ha : Admitted s G τ f h)
    (hfh : f ≤ h) (hTwo : 2 ≤ h) {cap : ℕ} (hp : 1 ≤ cap) (hRank : G.RuleRankLE cap)
    (hSol : ∀ X q, q ∈ G.grammar.rules X → ∀ j, solitary ((q.template.body j).map token))
    (Reg : RegularExpression A) (hMap : InNormalRange s {w : Word A | w.toList ∈ Reg.matches'})
    (e : Bool) (w : Word A)
    (hw : w ∈ evidenceWithEmpty (P.reduced ha.2.1 hfh ha.2.2.2.2.2 hTwo) e) :
    CappedProductDomain.AtMost (fullFactor Reg) (2*f*cap+2*f+1) w.toList := by
  let P' := P.reduced ha.2.1 hfh ha.2.2.2.2.2 hTwo
  have hw' : w = 1 ∨ w ∈ witnessSet P' := by
    cases e
    · exact .inr (by simpa [evidenceWithEmpty,P'] using hw)
    · simpa [evidenceWithEmpty,P'] using hw
  have names (X : N) (θ : Realized s G.grammar X) (i : Fin (G.grammar.fan X)) :
      fullFactor Reg (P'.name X θ i).val.toList := .inl (hMap _)
  have contexts (X : N) := normalizedParts P ha hfh hTwo Reg hMap X
  have collapse {u : List A} (H : CappedProductDomain.AtMost
      (fun w => fullFactor Reg w ∨ ∃ a, w = [a]) (2*f*cap+2*f+1) u) :
      CappedProductDomain.AtMost (fullFactor Reg) (2*f*cap+2*f+1) u := by
    obtain ⟨xs,hl,hm,he⟩ := H
    exact ⟨xs,hl,fun w hw => (hm w hw).elim id Or.inr,he⟩
  rcases hw' with rfl | hw
  · exact ⟨[],by simp,by simp,rfl⟩
  rcases (witnessSet_exact P').mp hw with ⟨X,θ,rfl⟩ | ⟨v,rfl⟩ | ⟨θ,rfl⟩
  · rw [nameWitness,←identity_eval (P'.name X θ)]
    apply collapse
    apply context_fill_capped (fullFactor Reg) (identity (G.grammar.fan X)) _ _
      f cap (G.grammar.fan_pos X) (ha.2.1 X) hp (fun _ => ha.2.1 X)
    · intro j; trivial
    · exact fun _ => names X θ
    · exact contexts X
  · rcases v with ⟨⟨⟨X,q⟩,hq⟩,xs⟩
    have hl := (G.exactRules _).mp hq
    unfold ruleWitness
    exact collapse (context_fill_capped (fullFactor Reg) q.template _ _ f cap (G.grammar.fan_pos X)
      (ha.2.1 X) (hRank X q hl) (fun i => ha.2.1 (q.child i)) (hSol _ _ hl)
      (fun i => names (q.child i) (xs i)) (contexts X))
  · let word := (P'.name G.start θ (startIndex G)).val
    change CappedProductDomain.AtMost (fullFactor Reg) (2*f*cap+2*f+1) word.toList
    exact ⟨[word.toList],by simp,fun _ h =>
      (List.mem_singleton.mp h).symm ▸ names G.start θ (startIndex G),by simp⟩

end P13.MCFG.CappedWitnessDomains
