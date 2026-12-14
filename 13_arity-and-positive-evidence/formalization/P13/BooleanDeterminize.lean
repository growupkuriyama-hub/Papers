import P13.ParikhProjectedCarry
import Mathlib.Data.Fintype.Powerset

/-! Determinize each linear-code NFA, take their finite product,
and search for a reachable state satisfying any requested Boolean
test on unions of the component languages. -/
namespace P13.BooleanAutomata
open P13.MCFG P13.BooleanFiniteReach P13.Parikh

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] (edge : Q→A→Q→Prop)
variable [∀ p a q, Decidable (edge p a q)]

def subsetStep (old : Finset Q) (a : A) : Finset Q :=
  Finset.univ.filter (fun q => ∃ p∈old,edge p a q)

omit [DecidableEq Q] in
theorem subsetStep_exact (old : Finset Q) (a : A) (q : Q) :
    q∈subsetStep edge old a ↔ ∃ p∈old,edge p a q := by simp [subsetStep]

omit [DecidableEq Q] in
theorem fold_subset_exact (old : Finset Q) (l : List A) (q : Q) :
    q ∈ l.foldl (subsetStep edge) old ↔ ∃ p∈old,Path edge p l q := by
  induction l generalizing old with
  | nil =>
    constructor
    · intro h; exact ⟨q,h,.nil _⟩
    · rintro ⟨p,hP,hL⟩; cases hL; exact hP
  | cons a l ih =>
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨r,hR,hP⟩
      obtain ⟨p,hP',hE⟩ := (subsetStep_exact edge _ _ _).mp hR
      exact ⟨p,hP',.cons hE hP⟩
    · rintro ⟨p,hP,h⟩
      cases h with
      | @cons p r q a l hE hR =>
        exact ⟨r,(subsetStep_exact edge _ _ _).mpr ⟨p,hP,hE⟩,hR⟩

variable {I : Type*} [Fintype I] {d : ℕ} (code : I→List (LinearCode (Fin d→ℕ)))

abbrev At (i : I) (j : Fin (code i).length) := (code i).get j

abbrev State := (i : I) → (j : Fin (code i).length) →
  Finset (VectorCarry.State (At code i j).base (Projected.periodMatrix (At code i j)))

def start : State code :=
  fun i j => {VectorCarry.start (At code i j).base (Projected.periodMatrix (At code i j))}

def step (q : State code) (a : Digits.Column d) : State code :=
  fun i j => subsetStep (Projected.edge (At code i j).base (Projected.periodMatrix (At code i j))) (q i j) a

def accepts (q : State code) (i : I) : Bool :=
  decide (∃ j : Fin (code i).length, ∃ r∈q i j,
    r∈Projected.accepting (At code i j).base (Projected.periodMatrix (At code i j)))

omit [Fintype I] in
theorem project_fold (q : State code) (l : List (Digits.Column d)) (i : I)
    (j : Fin (code i).length) :
    (l.foldl (step code) q) i j =
      l.foldl (subsetStep (Projected.edge (At code i j).base (Projected.periodMatrix (At code i j)))) (q i j) := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => exact ih (step code q a)

omit [Fintype I] in
theorem language_exact (l : List (Digits.Column d)) (i : I) :
    accepts code (l.foldl (step code) (start code)) i=true ↔
      ∃ C∈code i,C.accepts (Digits.read l) := by
  simp only [accepts,decide_eq_true_eq,project_fold]
  constructor
  · rintro ⟨j,r,hr,hA⟩
    obtain ⟨p,hP,hRun⟩ := (fold_subset_exact _ _ _ _).mp hr
    change p∈({VectorCarry.start (At code i j).base (Projected.periodMatrix (At code i j))} : Finset _) at hP
    obtain rfl := Finset.mem_singleton.mp hP
    exact ⟨At code i j,List.get_mem _ _,(Projected.one_code (At code i j) l).mp ⟨r,hA,hRun⟩⟩
  · rintro ⟨C,hC,hV⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hC
    obtain ⟨r,hA,hP⟩ := (Projected.one_code (At code i j) l).mpr hV
    exact ⟨j,r,(fold_subset_exact _ _ _ _).mpr ⟨_,Finset.mem_singleton_self _,hP⟩,hA⟩

variable [DecidableEq I]

def arc (p q : State code) : Prop := ∃ a : Digits.Column d,step code p a=q

instance (p q : State code) : Decidable (arc code p q) := by unfold arc; infer_instance

omit [Fintype I] [DecidableEq I] in
theorem reach_words (p q : State code) :
    Reach (arc code) p q ↔ ∃ l : List (Digits.Column d),l.foldl (step code) p=q := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[],rfl⟩
    | tail _ hA ih =>
      obtain ⟨l,hL⟩ := ih
      obtain ⟨a,ha⟩ := hA
      exact ⟨l++[a],by simp [List.foldl_append,hL,ha]⟩
  · rintro ⟨l,rfl⟩
    induction l generalizing p with
    | nil => exact .refl
    | cons a l ih =>
      exact (.tail .refl ⟨a,rfl⟩ : Reach (arc code) p (step code p a)).trans (ih (step code p a))

def existsAccepted (test : (I→Bool)→Bool) : Bool :=
  decide (∃ q∈reaches (arc code) (start code),test (accepts code q)=true)

theorem existsAccepted_exact (test : (I→Bool)→Bool) :
    existsAccepted code test=true ↔
      ∃ l : List (Digits.Column d),test (accepts code (l.foldl (step code) (start code)))=true := by
  unfold existsAccepted
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨q,hQ,hT⟩
    obtain ⟨l,rfl⟩ := (reach_words code _ _).mp ((reaches_exact ..).mp hQ)
    exact ⟨l,hT⟩
  · rintro ⟨l,hL⟩
    exact ⟨_,(reaches_exact ..).mpr ((reach_words code _ _).mpr ⟨l,rfl⟩),hL⟩

theorem existsVector_exact (test : (I→Bool)→Bool) :
    existsAccepted code test=true ↔
      ∃ (v : Fin d→ℕ) (answer : I→Bool),
        (∀ i,answer i=true ↔ ∃ C∈code i,C.accepts v) ∧ test answer=true := by
  rw [existsAccepted_exact]
  constructor
  · rintro ⟨l,hT⟩
    exact ⟨Digits.read l,accepts code (l.foldl (step code) (start code)),
      language_exact code l,hT⟩
  · rintro ⟨v,answer,hA,hT⟩
    let l := Digits.encode (Digits.sufficientWidth v) v
    have hv : Digits.read l=v := Digits.encode_read _ _ (Digits.sufficientWidth_valid v)
    have he : accepts code (l.foldl (step code) (start code))=answer := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [language_exact,hv,hA]
    exact ⟨l,he.symm ▸ hT⟩

end P13.BooleanAutomata
