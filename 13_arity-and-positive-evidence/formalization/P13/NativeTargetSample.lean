import P13.NativeTargetOrdinary

/-! Index the ordinary sample by finite realized labels, finite counted
rules with vectors for their children, and realized root labels.
No enumeration of parse trees is assumed finite. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext MCFG.FanOne
open scoped BigOperators

variable {A S : Type*} {N : Type} [Semigroup S] {f τ U : ℕ}
variable {s : PosWord A →ₙ* S} {G : CountedMCFG A N}
variable (P : TargetNames s G τ U)

abbrev OldRule (G : CountedMCFG A N) := {q : RuleId G.grammar // q∈G.ruleTable}

abbrev RuleVectors (s : PosWord A →ₙ* S) (G : CountedMCFG A N) :=
  (q : OldRule G) × (∀ j, Realized s G.grammar (q.val.2.child j))

def nameWitness (X : N) (θ : Realized s G.grammar X) : Word A :=
  (P.context X).fill (P.name X θ)

def ruleWitness (v : RuleVectors s G) : Word A :=
  (P.context v.1.val.1).fill
    (v.1.val.2.template.eval (fun j => P.name (v.1.val.2.child j) (v.2 j)))

theorem ruleWitness_eq {X : N} (q : Shape A N G.grammar.fan X) (hq : q∈G.grammar.rules X)
    (xs : ∀ j, Realized s G.grammar (q.child j)) (hF : ∀ X, G.grammar.fan X≤f)
    (hGood : G.grammar.Good) :
    ruleWitness P ⟨⟨⟨X,q⟩,(G.exactRules _).mpr hq⟩,xs⟩=
    (shortContext hF P X).fill ((targetOperation G.grammar hF hGood q hq).val.eval
      (fun j => shortName hF P (q.child j) (xs j))) := by
  unfold ruleWitness shortName
  rw [targetOperation_eval]
  exact (castContext_fill (targetSort_spec G.grammar hF X) _ _).symm

theorem ruleWitness_mem (hF : ∀ X, G.grammar.fan X≤f) (hGood : G.grammar.Good)
    (v : RuleVectors s G) : ruleWitness P v∈G.lang := by
  classical
  rcases v with ⟨⟨⟨X,q⟩,hq⟩,xs⟩
  have hq' := (G.exactRules _).mp hq
  have hFeas (j : Fin q.rank) := (xs j).property
  choose kids hType using hFeas
  have he : (fun j => realized s (kids j))=xs :=
    funext fun j => Subtype.ext (hType j)
  rw [←he,ruleWitness_eq P q hq' _ hF hGood]
  exact (target_rule_witness hF P hGood q hq' kids).2.2

variable [Fintype S]

noncomputable instance (s : PosWord A →ₙ* S) (G : CountedMCFG A N) :
    Fintype (RuleVectors s G) := by
  classical
  unfold RuleVectors
  infer_instance

theorem ruleVectors_card (hF : ∀ X, G.grammar.fan X≤f) {R : ℕ} (hR : G.RuleRankLE R) :
    Fintype.card (RuleVectors s G)≤G.ruleTable.card*(max 1 (Fintype.card S))^(f*R) := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : OldRule G, (max 1 (Fintype.card S))^(f*R) := by
      apply Finset.sum_le_sum
      intro q _
      rw [Fintype.card_pi]
      have hBd := hR q.val.1 q.val.2 ((G.exactRules _).mp q.property)
      let base := max 1 (Fintype.card S)
      calc
        _ ≤ ∏ _ : Fin q.val.2.rank, base^f :=
          Finset.prod_le_prod' (fun j _ => (realized_card s _ hF _).trans
            (Nat.pow_le_pow_left (le_max_right ..) f))
        _ = base^(f*q.val.2.rank) := by simp [←pow_mul]
        _ ≤ base^(f*R) := Nat.pow_le_pow_right (by dsimp only [base]; omega)
          (Nat.mul_le_mul_left _ hBd)
    _ = _ := by simp [Fintype.card_coe,Nat.mul_comm]

variable [Fintype N]

noncomputable def witnessSet : Finset (Word A) := by
  classical
  exact (Finset.univ.image (fun a : (X : N) × Realized s G.grammar X => nameWitness P a.1 a.2)) ∪
    (Finset.univ.image (ruleWitness P) ∪ Finset.univ.image (sentenceName P))

theorem witnessSet_exact {w : Word A} :
    w∈witnessSet P ↔ (∃ X θ, nameWitness P X θ=w) ∨
      (∃ v, ruleWitness P v=w) ∨ (∃ θ, sentenceName P θ=w) := by
  classical
  simp only [witnessSet,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and,Sigma.exists]

theorem witnessSet_subset (hF : ∀ X, G.grammar.fan X≤f) (hGood : G.grammar.Good) :
    (witnessSet P : Set (Word A)) ⊆ G.lang := by
  intro w hw
  rcases (witnessSet_exact P).mp hw with ⟨X,θ,rfl⟩|⟨v,rfl⟩|⟨θ,rfl⟩
  · exact P.name_accepted X θ
  · exact ruleWitness_mem P hF hGood v
  · exact sentenceName_mem P θ

theorem witnessSet_card (hF : ∀ X, G.grammar.fan X≤f) {R : ℕ} (hR : G.RuleRankLE R) :
    (witnessSet P).card≤(Fintype.card N+1)*(Fintype.card S)^f+
      G.ruleTable.card*(max 1 (Fintype.card S))^(f*R) := by
  classical
  calc
    _ ≤ Fintype.card ((X : N) × Realized s G.grammar X)+
        (Fintype.card (RuleVectors s G)+Fintype.card (Realized s G.grammar G.start)) := by
      unfold witnessSet
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans_eq Finset.card_univ) (Finset.card_image_le.trans_eq Finset.card_univ))
    _ ≤ _ := by
      have hx := realized_total_card s G.grammar hF
      have hy := ruleVectors_card (s:=s) hF hR
      have hz := realized_card s G.grammar hF G.start
      rw [Nat.add_mul,Nat.one_mul]
      omega

variable [DecidableEq A] [DecidableEq S] [Fintype A]

theorem witnessSet_replays {K : Finset (Word A)} (hK : witnessSet P⊆K)
    (hF : ∀ X, G.grammar.fan X≤f) (hf : 0<f) (hGood : G.grammar.Good) {R : ℕ}
    (hR : G.RuleRankLE R) : G.lang⊆(ordinary hf s K R).lang := by
  apply ordinary_target_inclusion K hf R hF P hGood hR
  · intro X θ
    exact hK ((witnessSet_exact P).mpr (.inl ⟨X,θ,rfl⟩))
  · intro X q hq kids
    let vs := fun j => realized s (kids j)
    let v : RuleVectors s G := ⟨⟨⟨X,q⟩,(G.exactRules _).mpr hq⟩,vs⟩
    have he := ruleWitness_eq P q hq vs hF hGood
    rw [←he]
    exact hK ((witnessSet_exact P).mpr (.inr (.inl ⟨v,rfl⟩)))
  · intro θ
    exact hK ((witnessSet_exact P).mpr (.inr (.inr ⟨θ,rfl⟩)))

end P13.MCFG.TupleLearning.NativeLearner
