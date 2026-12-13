import P13.FanOneMarked
import Mathlib.Tactic.Ring

/-! Count the actual finite MCFG presentation, not all possible RHSs.
One variable and one child slot are charged for each CFG nonterminal
occurrence; each literal is charged once. -/
namespace P13.MCFG.FanOne
open P11.FixedTyping

variable {A N : Type*} (G : GeneralCFG N A) (hPos : PositiveRules G)

abbrev RuleId (H : Grammar A N) := (X : N) × Shape A N H.fan X

def ruleCost {H : Grammar A N} (p : RuleId H) : ℕ :=
  1+p.2.rank+letters (List.ofFn p.2.template.body).flatten+
    (readVars (List.ofFn p.2.template.body).flatten).length

noncomputable def ruleTable : Finset (RuleId (grammar G)) := by
  classical
  exact G.rules.attach.image (fun p : G.RuleName => ⟨p.val.1,shape p.val.1 p.val.2 (hPos p.val p.property)⟩)

theorem ruleTable_exact (p : RuleId (grammar G)) :
    p∈ruleTable G hPos ↔ p.2∈(grammar G).rules p.1 := by
  classical
  constructor
  · intro h
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    exact legal_shape G r.property (hPos r.val r.property)
  · rintro ⟨rhs,hp,hr,hShape⟩
    rcases p with ⟨X,r⟩
    change r = shape X rhs hp at hShape
    subst r
    exact Finset.mem_image.mpr ⟨⟨(X,rhs),hr⟩,Finset.mem_attach _ _,rfl⟩

private theorem body_counts (xs : List (A⊕N)) :
    letters (body xs)+(children xs).length=xs.length := by
  have hp := body_length xs
  have hl : letters (body xs)+(readVars (body xs)).length=(body xs).length := by
    generalize body xs = ys
    induction ys with
    | nil => rfl
    | cons a ys ih => cases a <;> simp only [letters,readVars,List.length_cons] at * <;> omega
  rw [body_readVars,List.length_ofFn,hp] at hl
  exact hl

theorem ruleCost_shape (X : N) (xs : List (A⊕N)) (hp : xs≠[]) :
    ruleCost (H:=grammar G) ⟨X,shape X xs hp⟩=1+xs.length+(children xs).length := by
  change 1+(children xs).length+letters (List.ofFn (fun _ : Fin 1 => body xs)).flatten+
    (readVars (List.ofFn (fun _ : Fin 1 => body xs)).flatten).length=_
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [body_readVars,List.length_ofFn]
  have hh := body_counts xs
  omega

theorem grammar_rank {k : ℕ} (hRank : P13.Lower.RankAtMost G k) :
    ∀ X r, r∈(grammar G).rules X → r.rank ≤ k := by
  intro X r hr
  obtain ⟨rhs,hp,hG,rfl⟩ := hr
  exact (shape_rank X rhs hp).trans_le (hRank (X,rhs) hG)

noncomputable def presentationSize [Fintype N] : ℕ :=
  max 1 (Fintype.card N+∑ r∈ruleTable G hPos,ruleCost r)

theorem presentationSize_le [Fintype N] :
    presentationSize G hPos ≤ max 1 (Fintype.card N+2*G.presentationSize) := by
  classical
  let f : G.RuleName → RuleId (grammar G) :=
    fun p => ⟨p.val.1,shape p.val.1 p.val.2 (hPos p.val p.property)⟩
  have h : (∑ r ∈ ruleTable G hPos, ruleCost r) ≤ 2*G.presentationSize := by
    change (∑ r∈G.rules.attach.image f,ruleCost r) ≤ _
    calc
      _  ≤  ∑ p∈G.rules.attach, ruleCost (f p) :=
        Finset.sum_image_le_of_nonneg (f:=ruleCost) (fun _ _ => Nat.zero_le _)
      _  ≤  ∑ p∈G.rules.attach, 2*(p.val.2.length+1) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [ruleCost_shape]
        have he := body_counts p.val.2
        omega
      _ = _ := by
        rw [Finset.sum_attach G.rules (fun p : N × List (A⊕N) => 2*(p.2.length+1))]
        exact (Finset.mul_sum ..).symm
  exact max_le_max le_rfl (Nat.add_le_add_left h _)

end P13.MCFG.FanOne
