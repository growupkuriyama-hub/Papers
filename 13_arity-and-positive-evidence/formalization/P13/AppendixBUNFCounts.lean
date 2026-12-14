import P13.AppendixTypedReached
import P11.RetainedWordSize

/-! Exact BUNF count sufficient for the constant in Appendix A.5.
Unused alphabet symbols have no retained wrapper. The fork count
charges only nonempty tails, once per original RHS position. -/
namespace P13.AppendixLG
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG
open scoped BigOperators
variable {A N S : Type*} [DecidableEq N] [DecidableEq A] [Fintype N] [Fintype A]
variable (G : GeneralCFG N A)

def rhsTotal := ∑ r∈G.rules,r.2.length

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
theorem rhs_plus_rules_le_gsize : rhsTotal G+G.rules.card≤gsize G := by
  have he : rhsTotal G+G.rules.card=G.presentationSize := by
    unfold rhsTotal GeneralCFG.presentationSize
    rw [Finset.sum_add_distrib]
    simp
  rw [he]
  exact presentation_le_gsize G

omit [DecidableEq N] [Fintype N] [Fintype A] in
theorem terminal_count : G.terminals.card≤rhsTotal G := by
  unfold GeneralCFG.terminals rhsTotal
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ =>
    (List.toFinset_card_le _).trans (List.length_filterMap_le _ r.2))

omit [Fintype N] [Fintype A] in
theorem suffix_count : Fintype.card G.Suffix≤rhsTotal G+G.rules.card := by
  have he : rhsTotal G+G.rules.card=G.presentationSize := by
    unfold rhsTotal GeneralCFG.presentationSize
    rw [Finset.sum_add_distrib]
    simp
  exact G.suffix_card_bound.trans_eq he.symm

def forkPick (r : G.RuleName) (xs : List (A⊕N)) (hs : xs <:+ r.val.2) : G.Label×G.Label×G.Label :=
  match xs with
  | [] => (old G r.val.1,old G r.val.1,old G r.val.1)
  | x::w => (tail G r (x::w) hs,label G x,tail G r w ((List.suffix_cons _ _).trans hs))

omit [DecidableEq N] [DecidableEq A] [Fintype N] [Fintype A] in
theorem forkPick_congr (r : G.RuleName) {u v : List (A⊕N)}
    (h : u=v) (hu : u <:+ r.val.2) (hv : v <:+ r.val.2) :
    forkPick G r u hu=forkPick G r v hv := by
  subst v
  rfl

def nextFork (z : Σ r : G.RuleName,Fin r.val.2.length) : G.Label×G.Label×G.Label :=
  forkPick G z.1 (z.1.val.2.drop z.2.val) (List.drop_suffix _ _)

omit [Fintype N] [Fintype A] in
theorem fork_count : G.binaryTable.pair.card≤rhsTotal G := by
  have hc : Fintype.card (Σ r : G.RuleName,Fin r.val.2.length)=rhsTotal G := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,Finset.univ_eq_attach,rhsTotal]
    exact Finset.sum_attach G.rules (fun r => r.2.length)
  rw [←hc,←Finset.card_univ]
  apply Finset.card_le_card_of_surjOn (nextFork G)
  intro q hq
  obtain ⟨⟨r,rs,hs⟩,_,he⟩ := (Finset.mem_filterMap _ (f_inj:=by
      intro a b t ha hb
      rcases a with ⟨r₁,w₁,h₁⟩
      rcases b with ⟨r₂,w₂,h₂⟩
      cases w₁ with
      | nil => change t ∈ (none : Option (G.Label×G.Label×G.Label)) at ha; simp at ha
      | cons z₁ v₁ =>
        cases w₂ with
        | nil => change t ∈ (none : Option (G.Label×G.Label×G.Label)) at hb; simp at hb
        | cons z₂ v₂ =>
          have qa : tail G r₁ (z₁::v₁) h₁=t.1 := by
            cases z₁ with
            | inl a =>
              change t ∈ some (tail G r₁ (.inl a::v₁) h₁,wrap G a,tail G r₁ v₁ ((List.suffix_cons _ _).trans h₁)) at ha
              exact congrArg Prod.fst (Option.mem_some.mp ha)
            | inr X =>
              change t ∈ some (tail G r₁ (.inr X::v₁) h₁,old G X,tail G r₁ v₁ ((List.suffix_cons _ _).trans h₁)) at ha
              exact congrArg Prod.fst (Option.mem_some.mp ha)
          have qb : tail G r₂ (z₂::v₂) h₂=t.1 := by
            cases z₂ with
            | inl a =>
              change t ∈ some (tail G r₂ (.inl a::v₂) h₂,wrap G a,tail G r₂ v₂ ((List.suffix_cons _ _).trans h₂)) at hb
              exact congrArg Prod.fst (Option.mem_some.mp hb)
            | inr X =>
              change t ∈ some (tail G r₂ (.inr X::v₂) h₂,old G X,tail G r₂ v₂ ((List.suffix_cons _ _).trans h₂)) at hb
              exact congrArg Prod.fst (Option.mem_some.mp hb)
          exact Sum.inr.inj (Sum.inr.inj (qa.trans qb.symm))
    )).mp hq
  cases rs with
  | nil => change (none : Option (G.Label×G.Label×G.Label))=some q at he; cases he
  | cons x w =>
    have hEq : (tail G r (x::w) hs,label G x,tail G r w ((List.suffix_cons _ _).trans hs))=q := by
      cases x with
      | inl a =>
        change some (tail G r (.inl a::w) hs,wrap G a,tail G r w ((List.suffix_cons _ _).trans hs))=some q at he
        exact Option.some.inj he
      | inr X =>
        change some (tail G r (.inr X::w) hs,old G X,tail G r w ((List.suffix_cons _ _).trans hs))=some q at he
        exact Option.some.inj he
    obtain ⟨p,hp⟩ := hs
    have hLen : p.length<r.val.2.length := by rw [←hp,List.length_append,List.length_cons]; omega
    have hDrop : r.val.2.drop p.length=x::w := by rw [←hp]; simp
    refine ⟨⟨r,⟨p.length,hLen⟩⟩,Finset.mem_univ _,?_⟩
    exact (forkPick_congr G r hDrop _ ⟨p,hp⟩).trans hEq

omit [DecidableEq A] in
private theorem raw_count_sum {L : Type*} [Fintype L] (B : RuleTable L A) :
    Fintype.card B.raw.Production ≤ B.empty.card+B.letter.card+B.unit.card+B.pair.card := by
  classical
  let f (r : B.raw.Production) :
      (↥B.empty ⊕ (↥B.letter ⊕ (↥B.unit ⊕ ↥B.pair))) :=
    match r with
    | ⟨.inl X, h⟩ => .inl ⟨X,h⟩
    | ⟨.inr (.inl (X,a)), h⟩ => .inr (.inl ⟨(X,a),h⟩)
    | ⟨.inr (.inr (.inl (X,Y))), h⟩ => .inr (.inr (.inl ⟨(X,Y),h⟩))
    | ⟨.inr (.inr (.inr (X,Y,Z))), h⟩ => .inr (.inr (.inr ⟨(X,Y,Z),h⟩))
  let g : (↥B.empty ⊕ (↥B.letter ⊕ (↥B.unit ⊕ ↥B.pair))) → RuleIndex L A
    | .inl X => .inl X.val
    | .inr (.inl a) => .inr (.inl a.val)
    | .inr (.inr (.inl r)) => .inr (.inr (.inl r.val))
    | .inr (.inr (.inr r)) => .inr (.inr (.inr r.val))
  have h (p : B.raw.Production) : g (f p) = p.val := by
    obtain ⟨r, hr⟩ := p
    rcases r with X | ⟨X,a⟩ | ⟨X,Y⟩ | ⟨X,Y,Z⟩ <;> rfl
  have hc := Fintype.card_le_of_injective f (fun a b he => Subtype.ext ((h a).symm.trans ((congrArg g he).trans (h b))))
  simp only [Fintype.card_sum,Fintype.card_coe] at hc
  omega

theorem normalized_rule_count : Fintype.card G.binary.Production≤2*gsize G := by
  have hE : G.binaryTable.empty.card≤G.rules.card :=
    Finset.card_image_le.trans (by simp)
  have hU : G.binaryTable.unit.card≤G.rules.card :=
    Finset.card_image_le.trans (by simp)
  have hL : G.binaryTable.letter.card≤rhsTotal G :=
    Finset.card_image_le.trans (terminal_count G)
  have hP := fork_count G
  have h := raw_count_sum G.binaryTable
  have hS := rhs_plus_rules_le_gsize G
  change Fintype.card G.binaryTable.raw.Production≤2*gsize G
  omega

section Typed
variable [Semigroup S] [Fintype S] [DecidableEq S]
local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

noncomputable def labelEmbed (s : PosWord A →ₙ* S)
    (Y : G.binary.TypedRetained (extendTyping s)) :
    (N ⊕ (↥G.terminals ⊕ G.Suffix)) × WithOne S := by
  classical
  obtain ⟨⟨X,m⟩,hProd,hReach⟩ := Y
  refine (match X with
    | .inl X => .inl X
    | .inr (.inl a) => .inr (.inl ⟨a,?_⟩)
    | .inr (.inr t) => .inr (.inr t),m)
  obtain ⟨p⟩ := hProd
  exact reached_wrapper_is_terminal G hReach.eraseTypes p.eraseTypes

omit [Fintype N] [Fintype A] [Fintype S] [DecidableEq S] in
theorem labelEmbed_inj (s : PosWord A →ₙ* S) : Function.Injective (labelEmbed G s) := by
  let erase : N ⊕ (↥G.terminals ⊕ G.Suffix) → G.Label :=
    fun r => r.map id (Sum.map Subtype.val id)
  have h (x : G.binary.TypedRetained (extendTyping s)) :
      (erase (labelEmbed G s x).1,(labelEmbed G s x).2)=x.val := by
    rcases x with ⟨⟨x,m⟩,hP,hR⟩
    rcases x with X|a|t <;> rfl
  intro x y hEq
  apply Subtype.ext
  rw [←h x,←h y,hEq]

omit [DecidableEq S] in
theorem normalized_typed_counts (s : PosWord A →ₙ* S) :
    Fintype.card (G.binary.TypedRetained (extendTyping s))≤2*(Fintype.card S+1)*gsize G ∧
    Fintype.card (G.binary.refinement (extendTyping s)).Production≤2*(Fintype.card S+1)^2*gsize G := by
  have hCard : Fintype.card (WithOne S)=Fintype.card S+1 := Fintype.card_option
  have hL := Fintype.card_le_of_injective _ (labelEmbed_inj G s)
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe,hCard] at hL
  have hN : Fintype.card N+G.terminals.card+Fintype.card G.Suffix≤2*gsize G := by
    have hT := terminal_count G
    have hS := suffix_count G
    have hW : Fintype.card N+(rhsTotal G+G.rules.card)≤gsize G :=
      by
        have hr : rhsTotal G+G.rules.card=G.presentationSize := by
          unfold rhsTotal GeneralCFG.presentationSize
          rw [Finset.sum_add_distrib]
          simp
        rw [hr]
        unfold gsize GeneralCFG.presentationSize
        exact Nat.add_le_add_left (Finset.sum_le_sum (fun _ _ => by omega)) _
    omega
  refine ⟨hL.trans ?_,?_⟩
  · calc
      _ ≤ (2*gsize G)*(Fintype.card S+1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [Nat.mul_assoc,Nat.mul_comm (gsize G),←Nat.mul_assoc]
  · have hR := refinement_rule_count (G:=G.binary) (s:=extendTyping s)
    rw [hCard] at hR
    exact hR.trans ((Nat.mul_le_mul_right _ (normalized_rule_count G)).trans_eq
      (by rw [Nat.mul_assoc,Nat.mul_comm (gsize G),←Nat.mul_assoc]))

end Typed
end P13.AppendixLG
