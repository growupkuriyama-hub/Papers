import P13.AppendixHeavyPaths
import P13.Stage5HeavyGroup
import Mathlib.Data.Fintype.Prod

/-! Lemma A.4: exact additive accounting over the heavy-leaf paths.
One path contributes at most h times the sum of maximal RHS lengths. -/
namespace P13.AppendixForest.Forest

open P11.FixedTyping P13.AppendixHeavy
open scoped BigOperators
variable {A N S : Type*} {G : GeneralCFG N A}

def pathCost (D : N → ℕ) (τ : ℕ) (p : List (N×WithOne S)) :=
  (p.map fun x => D x.1*τ).sum
def pathsCost (D : N → ℕ) (τ : ℕ) (ps : List (List (N×WithOne S))) :=
  (ps.map (pathCost D τ)).sum

@[simp] theorem pathsCost_append (D : N → ℕ) (τ : ℕ) (ps qs : List (List (N×WithOne S))) :
    pathsCost D τ (ps++qs)=pathsCost D τ ps+pathsCost D τ qs := by
  simp [pathsCost,List.sum_append]

theorem pathsCost_below_map_cons (D : N → ℕ) (τ : ℕ) (x : N×WithOne S) (ps : List (List (N×WithOne S))) :
    pathsCost D τ ps≤pathsCost D τ (ps.map (x::·)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change pathCost D τ p+pathsCost D τ ps≤D x.1*τ+pathCost D τ p+pathsCost D τ (ps.map (x::·))
    omega

theorem pathsCost_prepend (D : N → ℕ) (τ : ℕ) (x : N×WithOne S) (ps : List (List (N×WithOne S))) :
    D x.1*τ+pathsCost D τ ps≤pathsCost D τ (prependBranch x ps) := by
  cases ps with
  | nil => simp [prependBranch,pathsCost,pathCost]
  | cons p ps =>
    have h := pathsCost_below_map_cons D τ x ps
    change D x.1*τ+(pathCost D τ p+pathsCost D τ ps)≤
      D x.1*τ+pathCost D τ p+pathsCost D τ (ps.map (x::·))
    omega

variable [Semigroup S]

theorem length_le_pathsCost (s : PosWord A →ₙ* S) (D : N → ℕ) (τ : ℕ) (hτ : 1≤τ)
    (hD : ∀ {X rhs},(X,rhs)∈G.rules → rhs.length≤D X)
    {ss} (f : Forest G ss) :
    f.yield.length≤ss.length*τ+pathsCost D τ (heavyPaths s τ f) := by
  induction f with
  | nil => simp [yield,heavyPaths,pathsCost]
  | letter a t ih =>
    change t.yield.length+1≤(_+1)*τ+pathsCost D τ (heavyPaths s τ t)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  | @step X rhs ss hr b t ihL ihR =>
    have hR : (X,rhs)∈G.rules := hr
    by_cases hH : τ<b.yield.length
    · have hCost := pathsCost_prepend D τ (X,val s b.yield) (heavyPaths s τ b)
      change D X*τ+pathsCost D τ (heavyPaths s τ b) ≤ _ at hCost
      have hProd := Nat.mul_le_mul_right τ (hD hR)
      simp only [yield,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,
        heavyPaths,if_pos hH,pathsCost_append]
      omega
    · simp only [yield,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,
        heavyPaths,if_neg hH,List.nil_append]
      omega

omit [Semigroup S] in
theorem nodup_pathCost_bound [Fintype N] [Fintype S] (D : N → ℕ) (τ : ℕ)
    {p : List (N×WithOne S)} (hp : p.Nodup) :
    pathCost D τ p≤(Fintype.card S+1)*(∑ X : N,D X)*τ := by
  classical
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  have hcard : Fintype.card (WithOne S)=Fintype.card S+1 := Fintype.card_option
  have hEq (q : List (N×WithOne S)) (hq : q.Nodup) :
      pathCost D τ q = ∑ z∈q.toFinset,D z.1*τ := by
    induction q with
    | nil => simp [pathCost]
    | cons x q ih =>
      obtain ⟨hN,hq'⟩ := List.nodup_cons.mp hq
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using hN)]
      change D x.1*τ+pathCost D τ q=_
      rw [ih hq']
  rw [hEq p hp]
  calc
    _ ≤ ∑ z : N×WithOne S,D z.1*τ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,← Nat.mul_assoc,← Finset.sum_mul]
      rw [←Finset.mul_sum]
      rfl

omit [Semigroup S] in
theorem sum_pathCost_bound {ps : List (List (N×WithOne S))} {B : ℕ} (D : N → ℕ) (τ : ℕ)
    (h : ∀ p∈ps,pathCost D τ p≤B) : pathsCost D τ ps≤ps.length*B := by
  induction ps with
  | nil => simp [pathsCost]
  | cons p ps ih =>
    have hP := h p List.mem_cons_self
    have hQ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change pathCost D τ p+pathsCost D τ ps≤(ps.length+1)*B
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem optimal_short [Fintype N] [Fintype S] [DecidableEq S] (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (hAll : ∀ e : S,e*e=e → e∈K.carrier) {e : S}
    (he : e*e=e) (heK : e∈K.carrier) (D : N → ℕ) (τ : ℕ) (hτ : 1≤τ)
    (hShort : G.HasShort τ) (hD : ∀ {X rhs},(X,rhs)∈G.rules → rhs.length≤D X)
    {ss} (f : Forest G ss) (hOpt : f.Optimal s) :
    f.yield.length≤(ss.length+constant S e*(Fintype.card S+1)*(∑ X : N,D X))*τ := by
  obtain ⟨xs,hV,hOld,hCount⟩ := leaves_certificate s hShort f
  have hc : (heavyPaths s τ f).length≤constant S e := by
    rw [←hCount]
    apply P13.AppendixHeavy.Stage5.marked_antichain_group G s hAll he heK hV
    rw [hOld]
    intro w hW heq
    obtain ⟨g,rfl⟩ := exists_of_parse hW
    exact (hOpt g heq).1
  have hP := sum_pathCost_bound D τ (ps:=heavyPaths s τ f)
    (fun p hp => nodup_pathCost_bound D τ (heavyPath_nodup s τ f hOpt hp))
  calc
    f.yield.length≤ss.length*τ+pathsCost D τ (heavyPaths s τ f) :=
      length_le_pathsCost s D τ hτ hD f
    _ ≤ ss.length*τ+constant S e*((Fintype.card S+1)*(∑ X : N,D X)*τ) :=
      Nat.add_le_add_left (hP.trans (Nat.mul_le_mul_right _ hc)) _
    _ = _ := by simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]

theorem short_typed_yield [Fintype N] [Fintype S] [DecidableEq S] (s : PosWord A →ₙ* S)
    {K : MinimalIdeal S} (hAll : ∀ e : S,e*e=e → e∈K.carrier) {e : S}
    (he : e*e=e) (heK : e∈K.carrier) (D : N → ℕ) (τ : ℕ) (hτ : 1≤τ)
    (hShort : G.HasShort τ) (hD : ∀ {X rhs},(X,rhs)∈G.rules → rhs.length≤D X)
    {ss w} (h : G.Parse ss w) :
    ∃ u,G.Parse ss u ∧ val s u=val s w ∧
      u.length≤(ss.length+constant S e*(Fintype.card S+1)*(∑ X : N,D X))*τ := by
  obtain ⟨f,rfl⟩ := exists_of_parse h
  obtain ⟨q,hQ,hM⟩ := exists_optimal s f
  exact ⟨q.yield,q.parse,hQ,optimal_short s hAll he heK D τ hτ hShort hD q hM⟩

end P13.AppendixForest.Forest
