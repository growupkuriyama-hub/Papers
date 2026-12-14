import KuriyamaMathlib.CFG.LeastSemantics

/-! Adjoin a fresh start symbol to a multiple-initial CFG. The fresh
symbol occurs on no RHS. The optional epsilon rule is useful for
positive-data reconstruction. All original yields remain unchanged. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def liftStartSymbol : MixedSymbol N α → MixedSymbol (Option N) α
  | .inl A => .inl (some A)
  | .inr a => .inr a

inductive StartRules (R : MixedRules N α) (I : Set N) (eps : Prop) :
    MixedRules (Option N) α
  | old (A : N) (rhs : List (MixedSymbol N α)) (hr : R A rhs) :
      StartRules R I eps (some A) (rhs.map liftStartSymbol)
  | initial (A : N) (hA : A ∈ I) :
      StartRules R I eps none [Sum.inl (some A)]
  | empty (h : eps) : StartRules R I eps none []

def startFamily (R : MixedRules N α) (I : Set N) (eps : Prop) :
    Option N → Set (Word α)
  | some A => LeastClosedLanguage R A
  | none => grammarLanguage R I ∪ {w | eps ∧ w=[]}

theorem rhsRealizes_liftStart (X : Option N → Set (Word α))
    (rhs : List (MixedSymbol N α)) (w : Word α) :
    RhsRealizes X (rhs.map liftStartSymbol) w ↔
      RhsRealizes (fun A => X (some A)) rhs w := by
  induction rhs generalizing w with
  | nil => rfl
  | cons s rhs ih =>
    cases s with
    | inl A =>
      constructor
      · rintro ⟨x,y,he,hx,hy⟩
        exact ⟨x,y,he,hx,(ih y).mp hy⟩
      · rintro ⟨x,y,he,hx,hy⟩
        exact ⟨x,y,he,hx,(ih y).mpr hy⟩
    | inr a =>
      constructor
      · rintro ⟨y,he,hy⟩
        exact ⟨y,he,(ih y).mp hy⟩
      · rintro ⟨y,he,hy⟩
        exact ⟨y,he,(ih y).mpr hy⟩

theorem startFamily_closed (R : MixedRules N α) (I : Set N) (eps : Prop) :
    GrammarClosed (StartRules R I eps) (startFamily R I eps) := by
  intro A w hw
  obtain ⟨rhs,hr,hy⟩ := hw
  cases hr with
  | old A rhs hr =>
    exact leastClosed_closed R A ⟨rhs,hr,(rhsRealizes_liftStart _ rhs w).mp hy⟩
  | initial A hA =>
    obtain ⟨x,y,he,hx,hy⟩ := hy
    have hy' : y=[] := hy
    subst y
    have hwx : w=x := by simpa using he
    rw [hwx]
    exact Or.inl ⟨A,hA,hx⟩
  | empty he =>
    exact Or.inr ⟨he,hy⟩

theorem start_old_yield (R : MixedRules N α) (I : Set N) (eps : Prop) (A : N) :
    LeastClosedLanguage (StartRules R I eps) (some A) = LeastClosedLanguage R A := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (startFamily_closed R I eps) (some A)
  · apply leastClosed_subset R
    intro B w hw
    obtain ⟨rhs,hr,hy⟩ := hw
    exact leastClosed_closed (StartRules R I eps) (some B)
      ⟨rhs.map liftStartSymbol,StartRules.old B rhs hr,
        (rhsRealizes_liftStart _ rhs w).mpr hy⟩

theorem start_new_yield (R : MixedRules N α) (I : Set N) (eps : Prop) :
    LeastClosedLanguage (StartRules R I eps) none =
      grammarLanguage R I ∪ {w | eps ∧ w=[]} := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (startFamily_closed R I eps) none
  · intro w hw
    rcases hw with ⟨A,hA,hw⟩ | ⟨he,hw⟩
    · have hx : w ∈ LeastClosedLanguage (StartRules R I eps) (some A) := by
        rw [start_old_yield]
        exact hw
      exact leastClosed_closed _ none
        ⟨[Sum.inl (some A)],StartRules.initial A hA,w,[],by simp,hx,rfl⟩
    · exact leastClosed_closed _ none ⟨[],StartRules.empty he,hw⟩

theorem start_language (R : MixedRules N α) (I : Set N) (eps : Prop) :
    grammarLanguage (StartRules R I eps) {none} =
      grammarLanguage R I ∪ {w | eps ∧ w=[]} := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    have he : A=none := hA
    subst A
    rw [start_new_yield] at hw
    exact hw
  · intro hw
    exact ⟨none,rfl,by rw [start_new_yield]; exact hw⟩

theorem start_language_no_epsilon (R : MixedRules N α) (I : Set N)
    (eps : Prop) (h : ¬ eps) :
    grammarLanguage (StartRules R I eps) {none} = grammarLanguage R I := by
  rw [start_language]
  ext w
  simp [h]

end KuriyamaMathlib
