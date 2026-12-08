import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

namespace P10

inductive GeneratedBy {A : Type} (moves : List (A → A)) (z : A) : A → Prop
  | seed : GeneratedBy moves z z
  | step {x} (f : A → A) : f ∈ moves → GeneratedBy moves z x → GeneratedBy moves z (f x)

section
variable {A : Type} [DecidableEq A]

def reachStep (moves : List (A → A)) (s : Finset A) : Finset A :=
  s ∪ (moves.map fun f => s.image f).foldr (· ∪ ·) ∅

theorem mem_reachStep (moves : List (A → A)) (s : Finset A) (x : A) :
    x ∈ reachStep moves s ↔ x ∈ s ∨ ∃ f ∈ moves, ∃ y ∈ s, f y=x := by
  unfold reachStep
  have h : x ∈ (moves.map fun f => s.image f).foldr (· ∪ ·) ∅ ↔
      ∃ f ∈ moves, ∃ y ∈ s, f y=x := by
    induction moves with
    | nil => simp
    | cons f ms ih =>
      simp only [List.map_cons,List.foldr_cons,Finset.mem_union,Finset.mem_image, ih,List.mem_cons]
      constructor
      · rintro (⟨y,hy,rfl⟩ | ⟨g,hg,y,hy,rfl⟩)
        · exact ⟨f,Or.inl rfl,y,hy,rfl⟩
        · exact ⟨g,Or.inr hg,y,hy,rfl⟩
      · rintro ⟨g,rfl | hg,y,hy,rfl⟩
        · exact Or.inl ⟨y,hy,rfl⟩
        · exact Or.inr ⟨g,hg,y,hy,rfl⟩
  rw [Finset.mem_union,h]

def reachStage (moves : List (A → A)) (z : A) : Nat → Finset A
  | 0 => {z}
  | n+1 => reachStep moves (reachStage moves z n)

theorem reachStage_subset_succ (moves : List (A → A)) (z : A) (n : Nat) :
    reachStage moves z n ⊆ reachStage moves z (n+1) :=
  fun _ hx => (mem_reachStep _ _ _).mpr (Or.inl hx)

theorem reachStage_sound (moves : List (A → A)) (z : A) (n : Nat) {x : A}
    (hx : x ∈ reachStage moves z n) : GeneratedBy moves z x := by
  induction n generalizing x with
  | zero =>
    have h : x = z := Finset.mem_singleton.mp hx
    exact h.symm ▸ GeneratedBy.seed
  | succ n ih =>
    rcases (mem_reachStep _ _ _).mp hx with h | ⟨f,hf,y,hy,he⟩
    · exact ih h
    · exact he ▸ GeneratedBy.step f hf (ih hy)

theorem reachStage_card_lower (moves : List (A → A)) (z : A) (n : Nat)
    (h : reachStage moves z n ≠ reachStage moves z (n+1)) :
    n+1 ≤ (reachStage moves z n).card := by
  induction n with
  | zero => simp [reachStage]
  | succ n ih =>
    have hprev : reachStage moves z n ≠ reachStage moves z (n+1) := by
      intro he
      exact h (congrArg (reachStep moves) he)
    exact lt_of_le_of_lt (ih hprev)
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨reachStage_subset_succ moves z n,hprev⟩))

theorem reachStage_fixed [Fintype A] (moves : List (A → A)) (z : A) :
    reachStage moves z (Fintype.card A) = reachStage moves z (Fintype.card A+1) := by
  by_contra h
  have h₁ := reachStage_card_lower moves z _ h
  have h₂ := Finset.card_le_card (Finset.subset_univ (reachStage moves z (Fintype.card A)))
  simp only [Finset.card_univ] at h₂
  omega

def finiteReach [Fintype A] (moves : List (A → A)) (z : A) : Finset A :=
  reachStage moves z (Fintype.card A)

theorem mem_finiteReach [Fintype A] (moves : List (A → A)) (z x : A) :
    x ∈ finiteReach moves z ↔ GeneratedBy moves z x := by
  constructor
  · exact reachStage_sound moves z _
  · intro h
    induction h with
    | seed =>
      unfold finiteReach
      generalize Fintype.card A = n
      induction n with
      | zero => exact Finset.mem_singleton_self _
      | succ n ih => exact reachStage_subset_succ moves z n ih
    | @step y f hf hy ih =>
      unfold finiteReach at *
      rw [reachStage_fixed moves z]
      exact (mem_reachStep _ _ _).mpr (Or.inr ⟨f,hf,y,ih,rfl⟩)

end

def tupleMove {A : Type} {n : Nat} (f : A → A) (x : Fin n → A) : Fin n → A := f ∘ x

def followMoves {A : Type} (word : List (A → A)) (x : A) : A :=
  word.foldl (fun v f => f v) x

theorem followMoves_append_one {A : Type} (w : List (A → A)) (f : A → A) (x : A) :
    followMoves (w ++ [f]) x = f (followMoves w x) := by simp [followMoves,List.foldl_append]

theorem generatedTuple_iff {A : Type} {n : Nat} (moves : List (A → A)) (z x : Fin n → A) :
    GeneratedBy (moves.map tupleMove) z x ↔
      ∃ w : List (A → A), (∀ f ∈ w, f ∈ moves) ∧ ∀ i, x i = followMoves w (z i) := by
  constructor
  · intro h
    induction h with
    | seed => exact ⟨[],by simp,fun _ => rfl⟩
    | @step y g hg hy ih =>
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      obtain ⟨w,hw,he⟩ := ih
      refine ⟨w++[f],?_,?_⟩
      · intro f' hf'
        rcases List.mem_append.mp hf' with hp | hp
        · exact hw _ hp
        · simpa using (List.mem_singleton.mp hp).symm ▸ hf
      · intro i
        rw [followMoves_append_one,←he]
        rfl
  · rintro ⟨w,hw,he⟩
    have h (w : List (A → A)) (hw : ∀ f ∈ w, f ∈ moves) :
        GeneratedBy (moves.map tupleMove) z (fun i => followMoves w (z i)) := by
      induction w using List.reverseRecOn with
      | nil => exact GeneratedBy.seed
      | append_singleton w f ih =>
        have hsub : ∀ g ∈ w, g ∈ moves := fun g hg => hw g (List.mem_append_left _ hg)
        have hf : f ∈ moves := hw f (by simp)
        simp only [followMoves_append_one]
        exact GeneratedBy.step (tupleMove f) (List.mem_map.mpr ⟨f,hf,rfl⟩) (ih hsub)
    exact (funext he).symm ▸ h w hw

theorem finiteTupleReach_spec {A : Type} [Fintype A] [DecidableEq A] {n : Nat}
    (moves : List (A → A)) (z x : Fin n → A) :
    x ∈ finiteReach (moves.map tupleMove) z ↔
      ∃ w : List (A → A), (∀ f ∈ w, f ∈ moves) ∧ ∀ i, x i = followMoves w (z i) :=
  (mem_finiteReach _ _ _).trans (generatedTuple_iff _ _ _)

theorem finiteTupleReach_card {A : Type} [Fintype A] [DecidableEq A] {n : Nat}
    (moves : List (A → A)) (z : Fin n → A) :
    (finiteReach (moves.map tupleMove) z).card ≤ (Fintype.card A)^n :=
  (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin])

end P10
