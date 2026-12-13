import P13.NativeTargetNames

/-! Witnesses of a true rule use the mother's common exterior. Turning
each child yield into its own short name leaves the mother's type and
distribution invariant, even for crossing component orders. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} {N : Type} [Semigroup S] {f τ U : ℕ}
variable {s : PosWord A →ₙ* S} {G : CountedMCFG A N}
variable (hF : ∀ X, G.grammar.fan X≤f) (P : TargetNames s G τ U)

def shortName (X : N) (θ : Realized s G.grammar X) :
    Objects A f (targetSort G.grammar hF X) :=
  targetTuple G.grammar hF X (P.name X θ)

def shortContext (X : N) : TupleContext A ((targetSort G.grammar hF X).val+1) :=
  castContext (targetSort_spec G.grammar hF X) (P.context X)

theorem shortName_equiv {X : N} (t : Tree G.grammar X) :
    typedEquiv s G.lang (targetTuple G.grammar hF X t.eval) (shortName hF P X (realized s t)) :=
  castTuple_equiv _ s (P.name_equiv X t)

theorem shortContext_accepts (X : N) (θ : Realized s G.grammar X) :
    (shortContext hF P X).fill (shortName hF P X θ)∈G.lang := by
  change (castContext (targetSort_spec G.grammar hF X) (P.context X)).fill (castTuple (targetSort_spec G.grammar hF X) (P.name X θ))∈G.lang
  rw [castContext_fill]
  exact P.name_accepted X θ

variable (hGood : G.grammar.Good)

theorem target_rule_witness {X : N} (q : Shape A N G.grammar.fan X)
    (hq : q∈G.grammar.rules X) (kids : ∀ j, Tree G.grammar (q.child j)) :
    let p := targetOperation G.grammar hF hGood q hq
    let x := shortName hF P X (realized s (.node q hq kids))
    let ys := fun j => shortName hF P (q.child j) (realized s (kids j))
    type s x=type s (p.val.eval ys) ∧ (shortContext hF P X).fill x∈G.lang ∧
      (shortContext hF P X).fill (p.val.eval ys)∈G.lang := by
  let p := targetOperation G.grammar hF hGood q hq
  let t : Tree G.grammar X := .node q hq kids
  let x := shortName hF P X (realized s t)
  let ys := fun j => shortName hF P (q.child j) (realized s (kids j))
  let xs := fun j => targetTuple G.grammar hF (q.child j) (kids j).eval
  let E := shortContext hF P X
  change type s x=type s (p.val.eval ys) ∧ E.fill x∈G.lang ∧ E.fill (p.val.eval ys)∈G.lang
  have heKids : typedEquiv s G.lang (p.val.eval xs) (p.val.eval ys) :=
    same_language_under_used_names s p (fun j => shortName_equiv hF P (kids j))
  have hX : p.val.eval xs=targetTuple G.grammar hF X t.eval :=
    targetOperation_eval G.grammar hF hGood q hq (fun j => (kids j).eval)
  have heHead := shortName_equiv hF P t
  refine ⟨heHead.1.symm.trans (hX ▸ heKids.1),shortContext_accepts hF P X _,?_⟩
  apply (accept_of_equiv heKids E).mp
  rw [hX]
  change (castContext (targetSort_spec G.grammar hF X) (P.context X)).fill (castTuple (targetSort_spec G.grammar hF X) t.eval)∈G.lang
  rw [castContext_fill]
  exact P.reaches X t

variable [DecidableEq A] [DecidableEq S]
local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff
variable (B : Finset (Word A)) (c : Word A→Word A) (K : Finset (Word A))
variable (hf : 0<f) (M : RowSource A f) (R : ℕ)

def NamedInPool : Prop :=
  ∀ X θ i, (shortName hF P X θ i).val∈B

def RulesPass : Prop :=
  ∀ X (q : Shape A N G.grammar.fan X) (hq : q∈G.grammar.rules X)
    (kids : ∀ j, Tree G.grammar (q.child j)),
    let p := targetOperation G.grammar hF hGood q hq
    let x := shortName hF P X (realized s (.node q hq kids))
    let ys := fun j => shortName hF P (q.child j) (realized s (kids j))
    p.val.body∈M q.rank (fun j => targetSort G.grammar hF (q.child j))
      (targetSort G.grammar hF X) ∧ (x,ys)∈namesTable B s c K p

set_option maxHeartbeats 1000000 in
theorem replay_whole_tree (hRank : G.RuleRankLE R) (hPool : NamedInPool hF P B)
    (hRules : RulesPass hF P hGood B c K M) {X : N} (t : Tree G.grammar X) :
    ∃ u : Tree (compiled B s c K hf M R).grammar
        (named B (targetSort G.grammar hF X) (shortName hF P X (realized s t)) (hPool X (realized s t))),
      u.eval=targetTuple G.grammar hF X t.eval := by
  induction t with
  | @node X q hq kids ih =>
    let p := targetOperation G.grammar hF hGood q hq
    let x := shortName hF P X (realized s (.node q hq kids))
    let ys := fun j => shortName hF P (q.child j) (realized s (kids j))
    obtain ⟨hp,htest⟩ := hRules X q hq kids
    choose u hu using ih
    obtain ⟨v,hv⟩ := replay_test B s c K hf M R (hRank X q hq) p hp x ys htest
      (hPool X _) (fun j => hPool (q.child j) _) u
    refine ⟨v,hv.trans ?_⟩
    rw [show (fun j => (u j).eval) =
        (fun j => targetTuple G.grammar hF (q.child j) (kids j).eval) from funext hu]
    exact targetOperation_eval G.grammar hF hGood q hq (fun j => (kids j).eval)

end P13.MCFG.TupleLearning.NativeLearner
