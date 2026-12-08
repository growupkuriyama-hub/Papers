import P10.SequentialTower
import Mathlib.Data.Fintype.Pi

namespace P10

noncomputable def forkValues {I A : Type} [Fintype A] (f : (I → A) → A)
    (Xs : I → Finset A) : Finset A :=
  open Classical in Finset.univ.filter fun p => ∃ v, (∀ i, v i ∈ Xs i) ∧ f v = p

theorem mem_forkValues {I A : Type} [Fintype A] (f : (I → A) → A)
    (Xs : I → Finset A) (p : A) :
    p ∈ forkValues f Xs ↔ ∃ v, (∀ i, v i ∈ Xs i) ∧ f v = p := by
  classical
  simp [forkValues]

theorem forkValues_card_child {I A : Type} [Fintype A] [DecidableEq I]
    (f : (I → A) → A) (Xs : I → Finset A) (i : I) (w : I → A)
    (hw : ∀ j, w j ∈ Xs j)
    (hinj : Set.InjOn (fun x => f (Function.update w i x)) (Xs i : Set A)) :
    (Xs i).card ≤ (forkValues f Xs).card := by
  classical
  have hmem (x : A) (hx : x ∈ Xs i) :
      f (Function.update w i x) ∈ forkValues f Xs := by
    apply (mem_forkValues _ _ _).mpr
    refine ⟨_,?_,rfl⟩
    intro j
    by_cases hj : j=i
    · subst j
      simpa using hx
    · simpa [Function.update_of_ne hj] using hw j
  let g (x : ↥(Xs i)) : ↥(forkValues f Xs) :=
    ⟨f (Function.update w i x.val),hmem x.val x.property⟩
  have hg : Function.Injective g := fun x y he =>
    Subtype.ext (hinj x.property y.property (congrArg Subtype.val he))
  simpa using Fintype.card_le_of_injective g hg

theorem forkValues_card_child_strict {I A : Type} [Fintype A] [DecidableEq I]
    (f : (I → A) → A) (Xs : I → Finset A) (i j : I) (hij : i ≠ j)
    (b : I → A) (hb : ∀ k, b k ∈ Xs k)
    (z : A) (hz : z ∈ Xs j) (hz' : z ≠ b j)
    (hinj : ∀ w, (∀ k, w k ∈ Xs k) →
      Set.InjOn (fun x => f (Function.update w i x)) (Xs i : Set A))
    (hs : ∀ v, (∀ k, v k ∈ Xs k) → f v = f b → v=b) :
    (Xs i).card < (forkValues f Xs).card := by
  classical
  let w := Function.update b j z
  have hw (k : I) : w k ∈ Xs k := by
    by_cases hk : k=j
    · subst k
      simpa [w] using hz
    · simpa [w,Function.update_of_ne hk] using hb k
  let image := (Xs i).image (fun x => f (Function.update w i x))
  have hsub : image ⊆ forkValues f Xs := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    apply (mem_forkValues _ _ _).mpr
    refine ⟨_,?_,rfl⟩
    intro k
    by_cases hk : k=i
    · subst k
      simpa using hx
    · simpa [Function.update_of_ne hk] using hw k
  have hbmem : f b ∈ forkValues f Xs := (mem_forkValues _ _ _).mpr ⟨_,hb,rfl⟩
  have hno : f b ∉ image := by
    intro hp
    obtain ⟨x,hx,hfx⟩ := Finset.mem_image.mp hp
    have hvalid (k : I) : Function.update w i x k ∈ Xs k := by
      by_cases hk : k=i
      · subst k
        simpa using hx
      · simpa [Function.update_of_ne hk] using hw k
    have hj := congrFun (hs _ hvalid hfx) j
    exact hz' (by simpa [Function.update_of_ne (Ne.symm hij),w] using hj)
  have hproper : image ⊂ forkValues f Xs :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hno (he ▸ hbmem)⟩
  have hcard := Finset.card_lt_card hproper
  change ((Xs i).image (fun x => f (Function.update w i x))).card < _ at hcard
  rwa [Finset.card_image_of_injOn (hinj w hw)] at hcard

end P10
