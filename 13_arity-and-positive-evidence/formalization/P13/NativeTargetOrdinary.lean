import P13.NativeTargetWitness

/-! Replaying every original derivation from the same ordinary sample.
The hypotheses here say exactly which words have to be observed; their
finite rule/type indexing and quantitative cost are handled separately. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} {N : Type} [DecidableEq A] [Semigroup S] [DecidableEq S]
variable {f τ U : ℕ} {s : PosWord A →ₙ* S} {G : CountedMCFG A N}
local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def startIndex (G : CountedMCFG A N) : Fin (G.grammar.fan G.start) :=
  Fin.cast G.rootFan.symm 0

def sentenceName (P : TargetNames s G τ U) (θ : Realized s G.grammar G.start) : Word A :=
  (P.name G.start θ (startIndex G)).val

omit [DecidableEq A] [DecidableEq S] in
theorem sentenceName_mem (P : TargetNames s G τ U) (θ : Realized s G.grammar G.start) :
    sentenceName P θ∈G.lang := by
  classical
  obtain ⟨t,ht⟩ := θ.property
  have he : realized s t=θ := Subtype.ext ht
  have h := P.name_equiv G.start t
  rw [he] at h
  let E : TupleContext A (G.grammar.fan G.start) :=
    castContext G.rootFan.symm (⟨1,Fin.elim0,1⟩ : TupleContext A 1)
  have hE (v : Tuple A (G.grammar.fan G.start)) : E.fill v=(v (startIndex G)).val := by
    have hu := castContext_fill G.rootFan.symm (⟨1,Fin.elim0,1⟩ : TupleContext A 1)
      (castTuple G.rootFan v)
    rw [castTuple_cancel G.rootFan] at hu
    rw [hu,fill_one,one_mul,mul_one]
    rfl
  have hSrc : E.fill t.eval∈G.lang := by
    rw [hE]
    exact ⟨t,rfl⟩
  have hDst := (accept_of_equiv h E).mp hSrc
  change E.fill (P.name G.start θ)∈G.lang at hDst
  simpa only [hE,sentenceName] using hDst

variable (B : Finset (Word A)) (c : Word A→Word A) (K : Finset (Word A))
variable (hf : 0<f) (M : RowSource A f) (R : ℕ)

theorem replay_start_cast {dst : Fin f} (hd : dst=root hf)
    (x : Objects A f dst) (hX : ∀ i,(x i).val∈B)
    (hWord : c (x (Fin.cast (congrArg (fun i : Fin f => i.val+1) hd).symm 0)).val∈K)
    (t : Tree (compiled B s c K hf M R).grammar (named B dst x hX)) :
    (t.eval (show Fin (fan B (named B dst x hX)) from
      (Fin.cast (congrArg (fun i : Fin f => i.val+1) hd).symm 0))).val∈
      (compiled B s c K hf M R).lang := by
  subst dst
  exact replay_start B s c K hf M R x hX hWord t

set_option maxHeartbeats 1000000 in
theorem replay_target_language (hF : ∀ X, G.grammar.fan X≤f) (P : TargetNames s G τ U)
    (hGood : G.grammar.Good) (hRank : G.RuleRankLE R) (hPool : NamedInPool hF P B)
    (hRules : RulesPass hF P hGood B c K M)
    (hStart : ∀ θ, c (sentenceName P θ)∈K) :
    G.lang ⊆ (compiled B s c K hf M R).lang := by
  rintro w ⟨t,rfl⟩
  let δ := targetSort G.grammar hF G.start
  let hd : δ=root hf := targetSort_root G.grammar hF G.rootFan hf
  let i : Fin (δ.val+1) := Fin.cast (congrArg (fun j : Fin f => j.val+1) hd).symm 0
  let j := startIndex G
  have hj : Fin.cast (targetSort_spec G.grammar hF G.start).symm i=j :=
    Fin.ext rfl
  let θ := realized s t
  obtain ⟨u,hu⟩ := replay_whole_tree hF P hGood B c K hf M R hRank hPool hRules t
  have hc : c (shortName hF P G.start θ i).val∈K := by
    change c (P.name G.start θ (Fin.cast (targetSort_spec G.grammar hF G.start).symm i)).val∈K
    rw [hj]
    exact hStart θ
  have hm := replay_start_cast (s:=s) B c K hf M R hd _ (hPool G.start θ) hc u
  change (u.eval i).val∈_ at hm
  rw [hu] at hm
  change (t.eval (Fin.cast (targetSort_spec G.grammar hF G.start).symm i)).val∈_ at hm
  rw [hj] at hm
  exact hm

variable [Fintype A]

theorem ordinary_target_inclusion (hF : ∀ X, G.grammar.fan X≤f) (P : TargetNames s G τ U)
    (hGood : G.grammar.Good) (hRank : G.RuleRankLE R)
    (hNames : ∀ X θ, (P.context X).fill (P.name X θ)∈K)
    (hRules : ∀ X (q : Shape A N G.grammar.fan X) (hq : q∈G.grammar.rules X)
      (kids : ∀ j, Tree G.grammar (q.child j)),
      (shortContext hF P X).fill ((targetOperation G.grammar hF hGood q hq).val.eval
        (fun j => shortName hF P (q.child j) (realized s (kids j))))∈K)
    (hStart : ∀ θ, sentenceName P θ∈K) : G.lang⊆(ordinary hf s K R).lang := by
  apply replay_target_language (pool K) id K hf (ordinarySource K) R hF P hGood hRank _ _ hStart
  · intro X θ i
    apply pool_exact.mpr
    let E := shortContext hF P X
    let x := shortName hF P X θ
    refine ⟨E.fill x,?_,component_factor E x i⟩
    change (castContext (targetSort_spec G.grammar hF X) (P.context X)).fill
      (castTuple (targetSort_spec G.grammar hF X) (P.name X θ))∈K
    rw [castContext_fill]
    exact hNames X θ
  · intro X q hq kids
    let E := shortContext hF P X
    let p := targetOperation G.grammar hF hGood q hq
    let θ := realized s (.node q hq kids)
    let x := shortName hF P X θ
    let ys := fun j => shortName hF P (q.child j) (realized s (kids j))
    have hX : E.fill x∈K := by
      change (castContext (targetSort_spec G.grammar hF X) (P.context X)).fill
        (castTuple (targetSort_spec G.grammar hF X) (P.name X θ))∈K
      rw [castContext_fill]
      exact hNames X θ
    exact ordinary_pass_enumerated s p E x ys
      (target_rule_witness hF P hGood q hq kids).1 hX (hRules X q hq kids)

end P13.MCFG.TupleLearning.NativeLearner
