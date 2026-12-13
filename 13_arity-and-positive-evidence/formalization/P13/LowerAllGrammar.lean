import P13.LowerFiveGeneralCFG
import P13.OriginalRuleThickness

/-! Discard the required-branch rules when only the full language
is needed. These rules would be unreachable and could not be charged
to rule-use thickness. The all rules, language and size are unchanged. -/
namespace P13.Lower.WitnessGrammar
open P11.FixedTyping P13.OriginalThickness FreeMonoid

variable {A : Type*}

noncomputable def allGrammar (a b xi : Word A) (n : ℕ) : GeneralCFG (Bounded n) A := by
  classical
  let G := general a b xi n (.all n)
  exact ⟨G.initial,G.rules.filter (fun r => r.1.1=false)⟩

private theorem headed_rule {a b xi : Word A} {n : ℕ} {r : LitRule A}
    (hr : r∈table a b xi n) (hAll : (cap n r.head).1=false) :
    (cap n r.head,r.spell n)∈(allGrammar a b xi n).rules := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r,hr,rfl⟩,hAll⟩

private theorem all_children {a b xi : Word A} {n : ℕ} {r : LitRule A}
    (hr : r∈table a b xi n) (hAll : (cap n r.head).1=false) :
    ∀ {X}, Sum.inr X∈r.spell n → X.1=false := by
  classical
  obtain ⟨key,_,rfl⟩ := Finset.mem_image.mp hr
  cases key <;> simp_all [rule,LitRule.spell,cap]

private theorem all_parse_to_general {a b xi : Word A} {n : ℕ}
    {s : List (A ⊕ Bounded n)} {w : List A} (p : (allGrammar a b xi n).Parse s w) :
    (general a b xi n (.all n)).Parse s w := by
  classical
  induction p with
  | nil => exact .nil
  | letter _ ih => exact .letter ih
  | step hr _ _ ih₁ ih₂ => exact .step (Finset.mem_filter.mp hr).1 ih₁ ih₂

private theorem general_parse_to_all {a b xi : Word A} {n : ℕ}
    {s : List (A ⊕ Bounded n)} {w : List A}
    (p : (general a b xi n (.all n)).Parse s w) :
    (∀ X, Sum.inr X∈s → X.1=false) → (allGrammar a b xi n).Parse s w := by
  classical
  induction p with
  | nil => intro _; exact .nil
  | letter _ ih => intro h; exact .letter (ih (fun X hx => h X (List.mem_cons_of_mem _ hx)))
  | @step X rhs rest u v hr p q ih₁ ih₂ =>
    intro h
    have hX := h X List.mem_cons_self
    obtain ⟨r,hr',hEq⟩ := Finset.mem_image.mp hr
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hEq
    subst X
    subst rhs
    exact .step (headed_rule hr' hX) (ih₁ (fun _ hh => all_children hr' hX hh))
      (ih₂ (fun X hx => h X (List.mem_cons_of_mem _ hx)))

theorem all_grammar_lang (a b xi : Word A) (n : ℕ) :
    (allGrammar a b xi n).lang={z | ∃ w, SourceParser.SrcWord n w ∧ encode a b xi w=z} := by
  have h := (general_lang a b xi n (.all n) (by rfl)).trans (all_lang a b xi n)
  rw [←h]
  ext w
  constructor
  · rintro ⟨X,hX,u,p,rfl⟩
    exact ⟨X,hX,u,all_parse_to_general p,rfl⟩
  · rintro ⟨X,hX,u,p,rfl⟩
    have hXX : X=cap n (.all n) := Finset.mem_singleton.mp hX
    subst X
    refine ⟨_,hX,u,general_parse_to_all p ?_,rfl⟩
    intro X hx
    have he : X=cap n (.all n) := Sum.inr.inj (List.mem_singleton.mp hx)
    subst X
    rfl

theorem all_grammar_size (a b xi : Word A) (n : ℕ) (h : a.length=b.length) :
    (allGrammar a b xi n).presentationSize ≤ (1+5*n)*(2*width a xi+3) := by
  classical
  refine (Nat.le_trans ?_ (general_size a b xi n (.all n))).trans (presentation_bound h n)
  unfold GeneralCFG.presentationSize
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end P13.Lower.WitnessGrammar
