import P13.IntervalMergeShapeCosts
import P13.IntervalMergeRuleThickness
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Count the actual normalized rules, charging each to one old rule
and one parent cut mask. The number of masks is exactly the
manuscript factor, uniformly in the old fan-out. -/
namespace P13.IntervalMerge
open P11.FixedTyping P13.MCFG P13.MCFG.FanOne P13.Lower
open scoped BigOperators
variable {A N : Type*}

theorem fanOf_one {d : ℕ} (h : d=1) (b : Cuts d) : fanOf b=1 := by
  subst d
  rw [fanOf,singleton_width]
  rfl

theorem start_value {d : ℕ} (h : d=1) (b : Cuts d) (x : Tuple A d) :
    ((mergeTuple b (by omega) x) (Fin.cast (fanOf_one h b).symm 0)).val =
      (x (Fin.cast h.symm 0)).val := by
  subst d
  have he := singleton_merge b x
  have hX : (0 : ℕ)<(List.ofFn (fun i => (mergeTuple b (by decide) x i).val)).length := by
    rw [List.length_ofFn,fanOf_one rfl b]
    decide
  have h := Native.same_index he hX (by simp : 0<[(x 0).val].length)
  simp only [List.getElem_ofFn,List.getElem_cons_zero] at h
  exact h

namespace Whole
variable (C : CountedMCFG A N) (O : OrderedOnly C.grammar)

abbrev Decor := Label C.grammar

abbrev Origin :=
  (r : {p : RuleId C.grammar // p∈C.ruleTable}) × Cuts (C.grammar.fan r.val.1)

noncomputable def send (p : Origin C) : RuleId (grammar C.grammar O) :=
  ⟨⟨p.1.val.1,p.2⟩,
    liftShape C.grammar p.2 p.1.val.2 (O p.1.val.1 p.1.val.2 ((C.exactRules p.1.val).mp p.1.property))⟩

noncomputable def table : Finset (RuleId (grammar C.grammar O)) := by
  classical
  exact Finset.univ.image (send C O)

theorem table_exact (p : RuleId (grammar C.grammar O)) : p∈table C O ↔ p.2∈(grammar C.grammar O).rules p.1 := by
  classical
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨q.1.val.2,(C.exactRules q.1.val).mp q.1.property,rfl⟩
  · rcases p with ⟨⟨X,b⟩,q⟩
    rintro ⟨r,hr,he⟩
    change liftShape C.grammar b r (O X r hr)=q at he
    refine Finset.mem_image.mpr ⟨⟨⟨⟨X,r⟩,(C.exactRules ⟨X,r⟩).mpr hr⟩,b⟩,Finset.mem_univ _,?_⟩
    exact congrArg (Sigma.mk (⟨X,b⟩ : Decor C)) he

def startCut : Cuts (C.grammar.fan C.start) := fun _ => false

noncomputable def normalized : CountedMCFG A (Decor C) where
  grammar := grammar C.grammar O
  start := ⟨C.start,startCut C⟩
  rootFan := fanOf_one C.rootFan _
  ruleTable := table C O
  exactRules := table_exact C O

theorem normalized_language : (normalized C O).lang=C.lang := by
  ext w
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨p,hp⟩ := backward C.grammar O q
    refine ⟨p,?_⟩
    change (q.eval (Fin.cast (fanOf_one C.rootFan _).symm 0)).val=w at hq
    rw [hp,start_value C.rootFan] at hq
    exact hq
  · rintro ⟨p,hp⟩
    obtain ⟨q,hq⟩ := forward C.grammar O p (startCut C)
    refine ⟨q,?_⟩
    change (q.eval (Fin.cast (fanOf_one C.rootFan _).symm 0)).val=w
    rw [hq,start_value C.rootFan]
    exact hp

theorem normalized_rank {r : ℕ} (hR : C.RuleRankLE r) : (normalized C O).RuleRankLE r := by
  intro X q hq
  obtain ⟨p,hp,rfl⟩ := hq
  exact hR X.1 p hp

theorem normalized_fan {f : ℕ} (hf : ∀ X,C.grammar.fan X≤f) :
    ∀ X,(normalized C O).grammar.fan X≤f := fun X =>
  (fanOf_le X.2 (C.grammar.fan_pos X.1)).trans (hf X.1)

theorem normalized_good : (normalized C O).grammar.Good := grammar_good C.grammar O

theorem count_decor [Fintype N] {f : ℕ} (hf : ∀ X,C.grammar.fan X≤f) :
    Fintype.card (Decor C)≤2^(f-1)*Fintype.card N := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ X : N,2^(f-1) := by
      apply Finset.sum_le_sum
      intro X _
      rw [cuts_card]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (hf X) 1)
    _ = _ := by simp [Nat.mul_comm]

theorem normalized_size [Fintype N] {f : ℕ} (hf : ∀ X,C.grammar.fan X≤f) :
    (normalized C O).g≤2^(f-1)*C.g := by
  classical
  let H := 2^(f-1)
  have hH : 1≤H := Nat.pow_pos (by decide : 0<2)
  have hS : (∑ p∈(normalized C O).ruleTable,ruleCost p)≤H*(∑ q∈C.ruleTable,ruleCost q) := by
    change (∑ p∈table C O,ruleCost p)≤_
    unfold table
    calc
      _ ≤ ∑ p : Origin C,ruleCost (send C O p) :=
        Finset.sum_image_le_of_nonneg (f:=ruleCost) (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ p : Origin C,ruleCost p.1.val := Finset.sum_le_sum (fun p _ =>
        lift_rule_cost O p.2 p.1.val.2 ((C.exactRules p.1.val).mp p.1.property))
      _ ≤ _ := by
        rw [Fintype.sum_sigma,Finset.mul_sum]
        rw [←Finset.sum_attach C.ruleTable (fun p => H*ruleCost p),Finset.univ_eq_attach]
        apply Finset.sum_le_sum
        intro p hp
        change (∑ _ : Cuts (C.grammar.fan p.val.1),ruleCost p.val)≤H*ruleCost p.val
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cuts_card]
        change (2^(C.grammar.fan p.val.1-1) : ℕ)*ruleCost p.val≤H*ruleCost p.val
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (hf p.val.1) 1))
  unfold CountedMCFG.g
  refine max_le ?_ ?_
  · exact Nat.mul_pos hH (show 1≤max 1 _ from le_max_left _ _)
  ·
    change Fintype.card (Decor C)+(∑ p∈(normalized C O).ruleTable,ruleCost p)≤_
    have hh := Nat.add_le_add (count_decor C hf) hS
    rw [←Nat.mul_add] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (le_max_right _ _))

end Whole
end P13.IntervalMerge
