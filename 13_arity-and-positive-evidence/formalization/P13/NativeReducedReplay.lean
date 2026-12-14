import P13.NativeTargetCost
import P13.NativeNormalizedNames

/-! Given a sparse presentation, the reduced finite rule search
replays the original words, not parses of their normalized versions. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext P13.Collect
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} {N : Type} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S]
variable {f h τ U : ℕ} {s : PosWord A →ₙ* S} {G : CountedMCFG A N}

local instance reducedReplayWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def SparseRule {r d : ℕ} {ar : Fin r→ℕ} (p : Rule A d ar) : Prop :=
  (∀ i (a : A), Sum.inl a∉p.body i) ∨ (r=0 ∧ (List.ofFn p.body).flatten.length=1)

omit [Fintype A] [DecidableEq A] in
theorem castRule_sparse {r d e : ℕ} {ar br : Fin r→ℕ}
    (h : d=e) (hc : ar=br) {p : Rule A d ar} (hp : SparseRule p) :
    SparseRule (castRule h hc p) := by
  subst e
  subst br
  exact hp

theorem reducedSource_pass {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) (hp : SparseRule p.val)
    (ht : p.val.body∈TemplateEnumeration.goodRowTable (max 1 (f*r))) :
    p.val.body∈reducedSource r src dst := by
  apply Finset.mem_filter.mpr
  refine ⟨ht,?_⟩
  change ((List.ofFn p.val.body).flatten.all
        (fun z => match z with | .inl _ => false | .inr _ => true) ||
        (decide (r=0) && decide ((List.ofFn p.val.body).flatten.length=1)))=true
  rw [Bool.or_eq_true]
  rcases hp with hp|⟨h0,h1⟩
  · left
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨row,hrow,ha⟩ := List.mem_flatten.mp ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    cases a with
    | inl a => exact (hp i a ha).elim
    | inr _ => rfl
  · right
    simp only [h0,h1,decide_true,Bool.and_self]

omit [Fintype A] [DecidableEq A] in
theorem sparse_short_rows {r d : ℕ} {ar : Fin r→ℕ} {p : Rule A d ar} (hp : SparseRule p) :
    (∀ i (a : A), Sum.inl a∉p.body i) ∨ (∀ i,(p.body i).length≤1) := by
  rcases hp with hp|⟨_,hl⟩
  · exact .inl hp
  · right
    intro i
    rw [←hl,List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    exact Finset.single_le_sum (f:=fun i => (p.body i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

variable [Fintype N]

noncomputable def normalizedWitnessSet (P : TargetNames s G τ U) : Finset (Word A) :=
  (witnessSet P).image (normalize s)

theorem normalizedWitnessSet_subset (hF : ∀ X, G.grammar.fan X≤f) (P : TargetNames s G τ U)
    (hGood : G.grammar.Good) (hL : SubTwo G.lang s) :
    (normalizedWitnessSet P : Set (Word A))⊆G.lang := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  have he := ((normalize_sound s v).dist G.lang hL) 1 1
  exact (by simpa only [one_mul,mul_one] using he : _ ↔ _).mp (witnessSet_subset P hF hGood hv)

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] [Fintype N] in
theorem rule_rank_le_witness_length (P : TargetNames s G τ U) (v : RuleVectors s G) :
    v.1.val.2.rank≤(ruleWitness P v).length := by
  rw [ruleWitness,length_fill,sum_rule_weight,List.sum_ofFn]
  have hSum : v.1.val.2.rank≤∑ j, totalLength (P.name (v.1.val.2.child j) (v.2 j)) := by
    calc
      _ = ∑ _j : Fin v.1.val.2.rank, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => total_positive (G.grammar.fan_pos _) _)
  omega

theorem reduced_rank_from_data (P : TargetNames s G τ U) (hAll : G.UsesAllLabels)
    (hT : ThicknessLE G.grammar G.start τ) {K : Finset (Word A)}
    (hK : normalizedWitnessSet P⊆K) : G.RuleRankLE (maximumLength K) := by
  classical
  have hProd (X : N) : Nonempty (Tree G.grammar X) := by
    obtain ⟨q,hq⟩ := hAll X
    obtain ⟨t,hU,_⟩ := hT X q hq
    obtain ⟨_,u,_⟩ := hU.locate_frame
    exact ⟨u⟩
  let kids (X : N) := Classical.choice (hProd X)
  intro X q hq
  let v : RuleVectors s G :=
    ⟨⟨⟨X,q⟩,(G.exactRules _).mpr hq⟩,fun j => realized s (kids (q.child j))⟩
  have hw : normalize s (ruleWitness P v)∈K :=
    hK (Finset.mem_image.mpr ⟨_,(witnessSet_exact P).mpr (.inr (.inl ⟨v,rfl⟩)),rfl⟩)
  exact (rule_rank_le_witness_length P v).trans
    ((normalize_sound s _).length_eq.trans_le (maximumLength_spec hw))

set_option maxHeartbeats 1300000 in
theorem reduced_target_inclusion (hf : 0<f) (hF : ∀ X, G.grammar.fan X≤f)
    (P : TargetNames s G τ U) (hGood : G.grammar.Good)
    (hfh : f≤h) (hL : SubUpTo s G.lang h) (hTwo : 2≤h)
    (hSparse : ∀ X (q : Shape A N G.grammar.fan X), q∈G.grammar.rules X → SparseRule q.template)
    (K : Finset (Word A)) (bs : List (Word A)) (Reg : RegularExpression A)
    (hReg : ∀ w : Word A, w.toList∈Reg.matches' → Fits bs w)
    (hMap : InNormalRange s {w | w.toList∈Reg.matches'})
    (cap : ℕ) (hRank : G.RuleRankLE cap)
    (hK : normalizedWitnessSet (P.reduced hF hfh hL hTwo)⊆K) :
    G.lang⊆(reduced (inventory bs Reg (maximumLength K)) hf s K cap).lang := by
  let P' := P.reduced hF hfh hL hTwo
  let B := inventory bs Reg (maximumLength K)
  let l := maximumLength K
  let W := {w : Word A | w.toList∈Reg.matches'}
  have hB : ∀ w∈W,w.length≤l → w∈B :=
    fun w hw hLen => (inventory_exact bs Reg l hReg w).mpr ⟨hLen,hw⟩
  have hLen : ∀ w : Word A, (normalize s w).length=w.length :=
    fun w => (normalize_sound s w).length_eq.symm
  have hW : ∀ w∈witnessSet P', normalize s w∈K :=
    fun w hw => hK (Finset.mem_image.mpr ⟨w,hw,rfl⟩)
  apply replay_target_language B (normalize s) K hf reducedSource cap hF P' hGood hRank
  · intro X θ i
    apply hB _ (reduced_shortName_range hF P hfh hL hTwo hMap X θ i)
    have hName := hW _ ((witnessSet_exact P').mpr (.inl ⟨X,θ,rfl⟩))
    have hTotal : (nameWitness P' X θ).length≤l :=
      (hLen _).symm.trans_le (maximumLength_spec hName)
    refine (total_ge_component (shortName hF P' X θ) i).trans ?_
    have hFill : (shortContext hF P' X).fill (shortName hF P' X θ)=nameWitness P' X θ :=
      castContext_fill (targetSort_spec G.grammar hF X) _ _
    have h' := length_fill (shortContext hF P' X) (shortName hF P' X θ)
    rw [hFill] at h'
    omega
  · intro X q hq kids
    let E := shortContext hF P' X
    let p := targetOperation G.grammar hF hGood q hq
    let θ := realized s (.node q hq kids)
    let x := shortName hF P' X θ
    let vs := fun j => realized s (kids j)
    let ys := fun j => shortName hF P' (q.child j) (vs j)
    let v : RuleVectors s G := ⟨⟨⟨X,q⟩,(G.exactRules _).mpr hq⟩,vs⟩
    have hp : SparseRule p.val := castRule_sparse _ _ (hSparse X q hq)
    have hX : normalize s (E.fill x)∈K :=
      hW _ ((witnessSet_exact P').mpr (.inl ⟨X,θ,castContext_fill _ _ _ |>.symm⟩))
    have hY : normalize s (E.fill (p.val.eval ys))∈K :=
      hW _ ((witnessSet_exact P').mpr (.inr (.inl ⟨v,ruleWitness_eq P' q hq vs hF hGood⟩)))
    obtain ⟨_,hBody,hTest⟩ := reduced_pass_enumerated s K B W (normalize s) hLen l
      (fun _ => maximumLength_spec) hB p E x ys (sparse_short_rows hp)
      (reduced_shortContext_range hF P hfh hL hTwo hMap X)
      (reduced_shortName_range hF P hfh hL hTwo hMap X θ)
      (fun j => reduced_shortName_range hF P hfh hL hTwo hMap (q.child j) (vs j))
      (target_rule_witness hF P' hGood q hq kids).1 hX hY
    exact ⟨reducedSource_pass p hp hBody,hTest⟩
  · intro θ
    exact hW _ ((witnessSet_exact P').mpr (.inr (.inr ⟨θ,rfl⟩)))

end P13.MCFG.TupleLearning.NativeLearner
