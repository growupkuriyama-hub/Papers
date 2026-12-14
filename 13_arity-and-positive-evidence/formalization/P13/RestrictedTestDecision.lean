import P13.IntrinsicTests

/-! Effective restricted diagnostic: enumerate exposed idempotents
using the supplied finite acceptance columns and apply the same
short-path fibre check only to those idempotents. -/
namespace P13.Diagnostics
open P11.FixedTyping P11.FixedTyping.Cayley P13.Observation

variable {A S : Type*} [Semigroup S] [DecidableEq S]

def testColumns (tests : List (S→Bool)) : Tests S :=
  {P | ∃ b∈tests, {x | b x=true}=P}

def evaluates (b : S→Bool) (p q : WithOne S) (e : S) : Bool :=
  (Option.map b (show Option S from p*(e : WithOne S)*q)).getD false

omit [DecidableEq S] in
theorem evaluates_exact (b : S→Bool) (p q : WithOne S) (e : S) :
    evaluates b p q e=true ↔ passes {x | b x=true} p q e := by
  unfold evaluates passes
  set y : WithOne S := p*(e : WithOne S)*q
  cases y using WithOne.recOneCoe with
  | one => simp; rfl
  | coe z => simp; rfl

private theorem bool_not_true (v : Bool) : (!v)=true ↔ v=false := by cases v <;> decide

def exposedBool (nodes : List S) (tests : List (S→Bool)) (e : S) : Bool :=
  decide (e*e=e) &&
    nodes.any (fun k =>
      decide (k*k=k ∧ k≠e ∧ e*k=k ∧ k*e=k) &&
        tests.any (fun b => (vertices nodes).any (fun p =>
          (vertices nodes).any (fun q => evaluates b p q e && !evaluates b p q k))))

theorem exposedBool_exact (nodes : List S) (tests : List (S→Bool)) (e : S)
    (hN : ∀ x, x∈nodes) : exposedBool nodes tests e=true ↔ Exposed (testColumns tests) e := by
  unfold exposedBool Exposed
  rw [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  constructor
  · rintro ⟨hE,k,_,hk⟩
    rw [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hk
    obtain ⟨hK,b,hb,hB⟩ := hk
    rw [List.any_eq_true] at hB
    obtain ⟨p,_,hp⟩ := hB
    rw [List.any_eq_true] at hp
    obtain ⟨q,_,hq⟩ := hp
    rw [Bool.and_eq_true,bool_not_true,evaluates_exact] at hq
    refine ⟨hE,k,hK,_,⟨b,hb,rfl⟩,p,q,hq.1,?_⟩
    exact fun h => Bool.noConfusion (hq.2.symm.trans ((evaluates_exact b p q k).mpr h))
  · rintro ⟨hE,k,hK,P,⟨b,hB,rfl⟩,p,q,hPass,hFail⟩
    refine ⟨hE,k,hN k,?_⟩
    rw [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    refine ⟨hK,b,hB,?_⟩
    rw [List.any_eq_true]
    refine ⟨p,vertices_complete nodes hN p,?_⟩
    rw [List.any_eq_true]
    refine ⟨q,vertices_complete nodes hN q,?_⟩
    rw [Bool.and_eq_true,bool_not_true,evaluates_exact]
    exact ⟨hPass,Bool.eq_false_iff.mpr (fun hb => hFail ((evaluates_exact b p q k).mp hb))⟩

variable [DecidableEq A]

def restrictedDecision (f : A→S) (nodes : List S) (L : List A) (tests : List (S→Bool)) : Bool :=
  let U := (prefixes f nodes L).value
  nodes.all (fun e => if exposedBool nodes tests e then
    (checkAlong f nodes L e U (suffixes f nodes L e).value).value else true)

theorem restrictedDecision_correct [Fintype S] (t : PosWord A →ₙ* S) (onto : Function.Surjective t)
    (nodes : List S) (L : List A) (tests : List (S→Bool)) (hN : nodes.Nodup)
    (hS : ∀ x, x∈nodes) (hL : ∀ a, a∈L) :
    restrictedDecision (fun a => t (letter a)) nodes L tests=true ↔
      RestrictedFibreCondition (testColumns tests) t := by
  unfold restrictedDecision RestrictedFibreCondition
  rw [List.all_eq_true]
  constructor
  · intro h e he
    have hScan := h e (hS e)
    rw [if_pos ((exposedBool_exact nodes tests e hS).mpr he)] at hScan
    exact (checkAlong_spec t onto nodes hN hS L hL e).mp hScan
  · intro h e _
    by_cases he : exposedBool nodes tests e=true
    · rw [if_pos he]
      exact (checkAlong_spec t onto nodes hN hS L hL e).mpr (h e ((exposedBool_exact nodes tests e hS).mp he))
    · rw [if_neg he]

end P13.Diagnostics
