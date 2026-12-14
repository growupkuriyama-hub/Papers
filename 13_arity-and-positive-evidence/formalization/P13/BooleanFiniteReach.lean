import P13.FiniteRuleChart
import P13.MCFGRun
import Mathlib.Data.Fintype.Prod

/-! Finite reachability with an explicit saturation certificate.
Used both for the zero-suffix closure and for final product
emptiness. -/
namespace P13.BooleanFiniteReach
open P13.FiniteRuleChart

variable {X : Type*}

inductive Reach (E : X→X→Prop) (s : X) : X→Prop
  | refl : Reach E s s
  | tail {p q : X} : Reach E s p → E p q → Reach E s q

theorem Reach.trans {E : X→X→Prop} {s p q : X} (h : Reach E s p) (h' : Reach E p q) : Reach E s q := by
  induction h' with
  | refl => exact h
  | tail _ he ih => exact .tail ih he

theorem Reach.reverse {E : X→X→Prop} {s p : X} (h : Reach E s p) : Reach (fun a b => E b a) p s := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (.tail .refl he : Reach (fun a b => E b a) _ _).trans ih

variable [Fintype X] [DecidableEq X] (E : X→X→Prop) [∀ p q, Decidable (E p q)]

def rules (s : X) : Finset (Rule X) :=
  insert ⟨s,[]⟩
    (((Finset.univ : Finset (X×X)).filter (fun e => E e.1 e.2)).image (fun e => ⟨e.2,[e.1]⟩))

theorem rules_exact (s : X) (r : Rule X) :
    r∈rules E s ↔ r=⟨s,[]⟩ ∨ ∃ p q, E p q ∧ r=⟨q,[p]⟩ := by
  simp only [rules,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (h|⟨⟨p,q⟩,h,he⟩)
    · exact .inl h
    · exact .inr ⟨p,q,h,he.symm⟩
  · rintro (h|⟨p,q,h,he⟩)
    · exact .inl h
    · exact .inr ⟨(p,q),h,he.symm⟩

def reaches (s : X) : Finset X := limited Finset.univ (rules E s)

theorem reaches_exact (s q : X) : q∈reaches E s ↔ Reach E s q := by
  rw [reaches,limited_iff Finset.univ (rules E s) (fun r _ => Finset.mem_univ r.head)]
  constructor
  · intro h
    induction h with
    | rule hr hOld ih =>
      rcases (rules_exact E s _).mp hr with rfl|⟨p,q,hP,rfl⟩
      · exact .refl
      · exact .tail (ih p List.mem_cons_self) hP
  · intro h
    induction h with
    | refl => exact .rule ((rules_exact E s _).mpr (.inl rfl)) (by simp)
    | @tail p q hP hE ih =>
      refine .rule ((rules_exact E s ⟨q,[p]⟩).mpr (.inr ⟨p,q,hE,rfl⟩)) (fun x hx => ?_)
      rwa [List.mem_singleton.mp hx]

section
open P13.MCFG
variable {A : Type*} {edge : X→A→X→Prop}

omit [Fintype X] [DecidableEq X] in
theorem Path.reverse_append_one {p q r : X} {l : List A} {a : A}
    (h : Path edge p l q) (he : edge q a r) : Path edge p (l++[a]) r :=
  h.append (.cons he (.nil _))

omit [Fintype X] [DecidableEq X] in
theorem reach_fixed_word (a : A) (s q : X) :
    Reach (fun p q => edge p a q) s q ↔ ∃ n, Path edge s (List.replicate n a) q := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,.nil _⟩
    | tail _ he ih =>
      obtain ⟨n,hN⟩ := ih
      exact ⟨n+1,by rw [List.replicate_add]; exact Path.reverse_append_one hN he⟩
  · rintro ⟨n,h⟩
    induction n generalizing q with
    | zero => cases h; exact .refl
    | succ n ih =>
      rw [List.replicate_add] at h
      obtain ⟨r,hL,hR⟩ := h.split _ _
      exact .tail (ih r hL) hR.single

end
end P13.BooleanFiniteReach
