import P13.TupleCandidateDomain
import Mathlib.Data.List.Chain

/-! All three template tests are executable: positive rows, exactly
one occurrence of each variable in its indexed order, and no adjacent
components of one child. The finite enumeration can therefore filter
raw rows, without quantifying over unknown targets. -/
namespace P13.MCFG.TemplateValidation
open P11.FixedTyping

variable {A : Type*} {n d : ℕ} {arity : Fin n→ℕ}

def AdjacentOK : Symbol A arity→Symbol A arity→Prop
  | .inr a, .inr b => a.1≠b.1
  | _, _ => True

instance (a b : Symbol A arity) : Decidable (AdjacentOK a b) := by
  cases a <;> cases b <;> unfold AdjacentOK <;> infer_instance

def separated : List (Symbol A arity)→Bool
  | a::b::p => decide (AdjacentOK a b) && separated (b::p)
  | _ => true

theorem separated_iff (p : List (Symbol A arity)) :
    separated p=true ↔ p.Chain' AdjacentOK := by
  induction p with
  | nil => simp [separated]
  | cons a p ih =>
    cases p with
    | nil => simp [separated]
    | cons b q => simp only [separated,Bool.and_eq_true,decide_eq_true_eq,ih,List.chain'_cons]

theorem nonAdjacent_iff (r : Rule A d arity) :
    r.NonAdjacent ↔ ∀ i, (r.body i).Chain' AdjacentOK := by
  constructor
  · intro h i
    apply List.chain'_iff_forall_rel_of_append_cons_cons.mpr
    intro a b u v hp
    cases a with
    | inl x => trivial
    | inr x =>
      cases b with
      | inl y => trivial
      | inr y =>
        apply h i u v x y
        rw [List.append_assoc]
        exact hp
  · intro h i p q x y he
    rw [List.append_assoc] at he
    exact (List.chain'_iff_forall_rel_of_append_cons_cons.mp (h i)) he

instance (r : Rule A d arity) : Decidable r.NonAdjacent :=
  decidable_of_iff (∀ i, separated (r.body i)=true)
    ⟨fun h => (nonAdjacent_iff r).mpr (fun i => (separated_iff _).mp (h i)),
      fun h i => (separated_iff _).mpr ((nonAdjacent_iff r).mp h i)⟩

instance (r : Rule A d arity) : Decidable r.Ordered := by
  unfold Rule.Ordered
  infer_instance

def WellFormed (rows : Fin d→List (Symbol A arity)) : Prop :=
  (∀ i, rows i≠[]) ∧ (readVars (List.ofFn rows).flatten).Perm (enumerate arity)

instance [DecidableEq A] (rows : Fin d→List (Symbol A arity)) : Decidable (WellFormed rows) := by
  unfold WellFormed
  infer_instance

def rule (rows : Fin d→List (Symbol A arity)) (h : WellFormed rows) : Rule A d arity :=
  ⟨rows,h.1,h.2⟩

/-- Returns the actual checked rule, not an arbitrary Boolean witness. -/
def validate [DecidableEq A] (rows : Fin d→List (Symbol A arity)) :
    Option {r : Rule A d arity // r.Ordered ∧ r.NonAdjacent} :=
  if h : WellFormed rows then
    let r := rule rows h
    if hg : r.Ordered ∧ r.NonAdjacent then some ⟨r,hg⟩ else none
  else none

theorem validate_sound [DecidableEq A] {rows : Fin d→List (Symbol A arity)}
    {r : {r : Rule A d arity // r.Ordered ∧ r.NonAdjacent}}
    (h : validate rows=some r) : r.val.body=rows := by
  unfold validate at h
  split at h
  · dsimp only at h
    split at h
    · exact congrArg (fun z : {r : Rule A d arity // r.Ordered ∧ r.NonAdjacent} => z.val.body)
        (Option.some.inj h).symm
    · contradiction
  · contradiction

theorem validate_complete [DecidableEq A]
    (r : {r : Rule A d arity // r.Ordered ∧ r.NonAdjacent}) :
    validate r.val.body=some r := by
  have h : WellFormed r.val.body := ⟨r.val.positive,r.val.linear⟩
  have he : rule r.val.body h=r.val := by cases r with | mk p hp => cases p; rfl
  unfold validate
  rw [dif_pos h]
  have hp : (rule r.val.body h).Ordered ∧ (rule r.val.body h).NonAdjacent := he.symm ▸ r.property
  dsimp only
  rw [dif_pos hp]
  exact congrArg Option.some (Subtype.ext he)

end P13.MCFG.TemplateValidation
