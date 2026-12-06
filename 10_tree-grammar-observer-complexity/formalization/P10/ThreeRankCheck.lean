import P10.LayeredBounds
import P10.ThreeQuotientBucket

namespace P10.ThreeLower

def slotSet (w : Nat) : Finset (Fin 2) :=
  Finset.univ.filter fun i => w.testBit i.val

@[simp] theorem mem_slotSet {w : Nat} {i : Fin 2} :
    i ∈ slotSet w ↔ w.testBit i.val=true := by simp [slotSet]

def slotCode (J : Finset (Fin 2)) : Nat :=
  (if (0 : Fin 2) ∈ J then 1 else 0)+(if (1 : Fin 2) ∈ J then 2 else 0)

theorem slotCode_complete (J : Finset (Fin 2)) :
    slotSet (slotCode J)=J ∧ slotCode J ∈ ([0,1,2,3] : List Nat) :=
  (by decide : ∀ J : Finset (Fin 2), slotSet (slotCode J)=J ∧ slotCode J ∈ ([0,1,2,3] : List Nat)) J

def vec2 (x y : A) : Fin 2 → A := ![x,y]

theorem vec2_eq (v : Fin 2 → A) : vec2 (v 0) (v 1)=v := by
  funext i
  have h : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
  rcases h i with rfl | rfl <;> rfl

def checkRankChoice (m : A → A → A) (ρ : A → Nat) (x y : A) (J : Nat) : Bool :=
  (J.testBit 0 || decide (ρ x≤ρ (m x y))) &&
  (J.testBit 1 || decide (ρ y≤ρ (m x y))) &&
  elements.all (fun u => elements.all fun v =>
    if (J.testBit 0 || u == x) && (J.testBit 1 || v == y) then m u v == m x y else true)

theorem checkRankChoice_sound (m : A → A → A) (ρ : A → Nat) (x y : A) (J : Nat)
    (h : checkRankChoice m ρ x y J=true) :
    ValidRank (namedBinaryObserver m) ρ none (vec2 x y) (slotSet J) := by
  simp only [checkRankChoice,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  constructor
  · intro w hw
    change m (w 0) (w 1)=m x y
    have h0 : J.testBit 0=true ∨ (w 0 == x)=true := by
      by_cases hbit : J.testBit 0=true
      · exact Or.inl hbit
      · exact Or.inr (beq_iff_eq.mpr (hw 0 (fun hj => hbit (mem_slotSet.mp hj))))
    have h1 : J.testBit 1=true ∨ (w 1 == y)=true := by
      by_cases hbit : J.testBit 1=true
      · exact Or.inl hbit
      · exact Or.inr (beq_iff_eq.mpr (hw 1 (fun hj => hbit (mem_slotSet.mp hj))))
    have hh := h.2 (w 0) (mem_elements _) (w 1) (mem_elements _)
    have hp : (J.testBit 0=true ∨ (w 0 == x)=true) ∧ (J.testBit 1=true ∨ (w 1 == y)=true) :=
      ⟨h0,h1⟩
    rw [if_pos hp] at hh
    exact beq_iff_eq.mp hh
  · intro i hi
    have hh : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
    rcases hh i with rfl | rfl
    · exact h.1.1.resolve_left (fun hf => hi (mem_slotSet.mpr hf))
    · exact h.1.2.resolve_left (fun hf => hi (mem_slotSet.mpr hf))

theorem checkRankChoice_complete (m : A → A → A) (ρ : A → Nat) (x y : A) (J : Nat)
    (h : ValidRank (namedBinaryObserver m) ρ none (vec2 x y) (slotSet J)) :
    checkRankChoice m ρ x y J=true := by
  simp only [checkRankChoice,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases h0 : J.testBit 0=true
    · exact Or.inl h0
    · exact Or.inr (h.weak 0 (fun hm => h0 (mem_slotSet.mp hm)))
  · by_cases h1 : J.testBit 1=true
    · exact Or.inl h1
    · exact Or.inr (h.weak 1 (fun hm => h1 (mem_slotSet.mp hm)))
  · intro u hu v hv
    by_cases hp : (J.testBit 0=true ∨ (u==x)=true) ∧ (J.testBit 1=true ∨ (v==y)=true)
    · rw [if_pos hp,beq_iff_eq]
      apply h.free (vec2 u v)
      intro i hi
      have hall : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
      rcases hall i with rfl | rfl
      · exact beq_iff_eq.mp (hp.1.resolve_left (fun hx => hi (mem_slotSet.mpr hx)))
      · exact beq_iff_eq.mp (hp.2.resolve_left (fun hx => hi (mem_slotSet.mpr hx)))
    · exact if_neg hp

def selectors : List Nat := [0,1,2,3]

def checkAdmissible (m : A → A → A) (ρ : A → Nat) : Bool :=
  elements.all (fun x => elements.all fun y => selectors.any (checkRankChoice m ρ x y))

def checkStrictRank (m : A → A → A) (ρ : A → Nat) : Bool :=
  elements.all (fun x => elements.all fun y => selectors.any fun J =>
    checkRankChoice m ρ x y J &&
    !(decide (ρ x=ρ (m x y)) && !J.testBit 0 && decide (ρ y=ρ (m x y)) && !J.testBit 1))

theorem checkAdmissible_sound (m : A → A → A) (ρ : A → Nat) (h : checkAdmissible m ρ=true) :
    RankAdmissible (namedBinaryObserver m) ρ := by
  intro f v
  cases f with
  | some f =>
    refine ⟨∅,⟨?_,?_⟩⟩
    · intro w _
      have hh : v=w := funext fun i => Fin.elim0 i
      rw [hh]
    · exact fun i => Fin.elim0 i
  | none =>
    have hm := List.all_eq_true.mp (List.all_eq_true.mp h (v 0) (mem_elements _)) (v 1) (mem_elements _)
    obtain ⟨J,_,hj⟩ := List.any_eq_true.mp hm
    rw [← vec2_eq v]
    exact ⟨slotSet J,checkRankChoice_sound m ρ _ _ _ hj⟩

theorem checkStrictRank_sound (m : A → A → A) (ρ : A → Nat) (h : checkStrictRank m ρ=true) :
    CostRanking (namedBinaryObserver m) ρ := by
  intro f v
  cases f with
  | some f =>
    refine ⟨∅,⟨?_,?_⟩,?_⟩
    · intro w _
      have hh : v=w := funext fun i => Fin.elim0 i
      rw [hh]
    · exact fun i => Fin.elim0 i
    · exact fun i => Fin.elim0 i
  | none =>
    have hm := List.all_eq_true.mp (List.all_eq_true.mp h (v 0) (mem_elements _)) (v 1) (mem_elements _)
    obtain ⟨J,_,hj⟩ := List.any_eq_true.mp hm
    rw [Bool.and_eq_true] at hj
    refine ⟨slotSet J,vec2_eq v ▸ checkRankChoice_sound m ρ _ _ _ hj.1,?_⟩
    intro i j hi hj' he hf
    have hall : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
    have ha : (v 0 : A) = v 0 := rfl
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · rfl
    · have h0 : J.testBit 0=false := by simpa using hi
      have h1 : J.testBit 1=false := by simpa using hj'
      change ρ (v 0)=ρ (m (v 0) (v 1)) at he
      change ρ (v 1)=ρ (m (v 0) (v 1)) at hf
      simp [h0,h1,he,hf] at hj
    · have h0 : J.testBit 0=false := by simpa using hj'
      have h1 : J.testBit 1=false := by simpa using hi
      change ρ (v 1)=ρ (m (v 0) (v 1)) at he
      change ρ (v 0)=ρ (m (v 0) (v 1)) at hf
      simp [h0,h1,he,hf] at hj
    · rfl

end P10.ThreeLower
