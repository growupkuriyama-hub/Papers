import P13.NativeTargetSample

/-! The ordinary witness size comes from walls of length at most T,
at most T literal letters per old rule, and one short name per child.
The literal bound is charged to a real successful use of the rule. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext MCFG.FanOne

variable {A S : Type*} {N : Type} [Semigroup S] {f τ U : ℕ}
variable {s : PosWord A →ₙ* S} {G : CountedMCFG A N}
variable (P : TargetNames s G τ U)

theorem uses_letters_bound {X Y : N} {q : Shape A N G.grammar.fan X} {t : Tree G.grammar Y}
    (h : Uses q t) : letters (List.ofFn q.template.body).flatten≤t.weight := by
  induction h with
  | root h kids =>
    change (_ : ℕ) ≤ totalLength (Tree.node q h kids).eval
    rw [Tree.node_weight]
    exact Nat.le_add_right ..
  | @down Y u h kids i sub ih => exact ih.trans (Tree.child_weight_le u h kids i)

theorem literal_budget (hT : ThicknessLE G.grammar G.start τ) (q : OldRule G) :
    letters (List.ofFn q.val.2.template.body).flatten≤τ := by
  obtain ⟨t,ht,hLen⟩ := hT q.val.1 q.val.2 ((G.exactRules _).mp q.property)
  exact (uses_letters_bound ht).trans hLen

theorem ruleWitness_length (hT : ThicknessLE G.grammar G.start τ)
    {R : ℕ} (hR : G.RuleRankLE R) (v : RuleVectors s G) :
    (ruleWitness P v).length≤2*τ+R*U := by
  unfold ruleWitness
  rw [length_fill,sum_rule_weight,List.sum_ofFn]
  have hL := literal_budget hT v.1
  have hR' := hR v.1.val.1 v.1.val.2 ((G.exactRules _).mp v.1.property)
  have hE := P.context_length v.1.val.1
  have hSum : (∑ j, totalLength (P.name (v.1.val.2.child j) (v.2 j)))≤v.1.val.2.rank*U := by
    calc
      _ ≤ ∑ _ : Fin v.1.val.2.rank, U := Finset.sum_le_sum (fun j _ => P.name_length _ _)
      _ = _ := by simp
  have hM := Nat.mul_le_mul_right U hR'
  omega

theorem nameWitness_length (X : N) (θ : Realized s G.grammar X) :
    (nameWitness P X θ).length≤τ+U := by
  rw [nameWitness,length_fill]
  exact Nat.add_le_add (P.context_length X) (P.name_length X θ)

theorem sentenceName_length (θ : Realized s G.grammar G.start) :
    (sentenceName P θ).length≤U :=
  (total_ge_component (P.name G.start θ) (startIndex G)).trans (P.name_length _ _)

variable [Fintype S] [Fintype N]

theorem witnessSet_length (hT : ThicknessLE G.grammar G.start τ)
    {R : ℕ} (hR : G.RuleRankLE R) {w : Word A} (hw : w∈witnessSet P) :
    w.length≤2*τ+max 1 R*U := by
  have hU : U≤max 1 R*U := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right U (le_max_left 1 R)
  rcases (witnessSet_exact P).mp hw with ⟨X,θ,rfl⟩|⟨v,rfl⟩|⟨θ,rfl⟩
  · have h := nameWitness_length P X θ
    omega
  · exact (ruleWitness_length P hT hR v).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (le_max_right 1 R)) _)
  · have h := sentenceName_length P θ
    omega

theorem g_ge_labels : Fintype.card N≤G.g :=
  (Nat.le_add_right ..).trans (le_max_right ..)

theorem g_ge_rules : G.ruleTable.card≤G.g := by
  classical
  have h : (∑ _q ∈ G.ruleTable, (1:ℕ)) ≤ ∑ q ∈ G.ruleTable, ruleCost q := by
    apply Finset.sum_le_sum
    intro q _
    unfold ruleCost
    omega
  calc
    _ = ∑ _q ∈ G.ruleTable, (1:ℕ) := by simp
    _ ≤ _ := h
    _ ≤ Fintype.card N+∑ q ∈ G.ruleTable, ruleCost q := Nat.le_add_left ..
    _ ≤ G.g := le_max_right ..

def ordinaryCountConstant (S : Type*) [Fintype S] (f R : ℕ) : ℕ :=
  2*(Fintype.card S)^f + (max 1 (Fintype.card S))^(f*R)

theorem witnessSet_linear (hF : ∀ X, G.grammar.fan X≤f) {R : ℕ} (hR : G.RuleRankLE R) :
    (witnessSet P).card≤ordinaryCountConstant S f R*G.g := by
  have hN : Fintype.card N+1≤2*G.g := by
    have h := g_ge_labels (G:=G)
    have h1 : 1≤G.g := le_max_left ..
    omega
  refine (witnessSet_card P hF hR).trans ((Nat.add_le_add
    (Nat.mul_le_mul_right _ hN) (Nat.mul_le_mul_right _ (g_ge_rules (G:=G)))).trans_eq ?_)
  unfold ordinaryCountConstant
  rw [Nat.add_mul]
  ac_rfl

theorem witnessSet_cost (hF : ∀ X, G.grammar.fan X≤f) (hT : ThicknessLE G.grammar G.start τ)
    {R : ℕ} (hR : G.RuleRankLE R) :
    (∑ w∈witnessSet P, (w.length+1))≤
      ordinaryCountConstant S f R*G.g*(2*τ+max 1 R*U+1) := by
  calc
    _ ≤ ∑ _w∈witnessSet P, (2*τ+max 1 R*U+1) :=
      Finset.sum_le_sum (fun w hw => Nat.add_le_add_right (witnessSet_length P hT hR hw) 1)
    _ = _ := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (witnessSet_linear P hF hR)

end P13.MCFG.TupleLearning.NativeLearner
