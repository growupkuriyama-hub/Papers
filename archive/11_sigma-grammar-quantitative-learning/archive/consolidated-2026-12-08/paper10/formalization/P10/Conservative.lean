import P10.CharacteristicBound
import Mathlib.Data.List.Induction

namespace P10
open scoped BigOperators
namespace Reconstruction

theorem derives_supported_self {S : Signature.{0}} (a : Algebra S A)
    (D : Set (Term S)) (t : Term S) (h : Supported D t) :
    (grammar a D).Derives (cls a ⟨t,h⟩) t := by
  induction t with
  | node f cs ih =>
    let qs (i : Fin (S.arity f)) := cls a ⟨cs i,supported_child h i⟩
    exact RTG.Derives.node (qs := qs) ⟨cs,h,rfl,fun _ => rfl⟩
      (fun i => ih i (supported_child h i))

theorem data_in_output {S : Signature.{0}} (a : Algebra S A) (D : Set (Term S)) :
    D ⊆ output a D := by
  intro t ht
  have h : Supported D t := ⟨.hole,ht⟩
  exact ⟨cls a ⟨t,h⟩,⟨⟨t,h⟩,ht,rfl⟩,derives_supported_self a D t h⟩

end Reconstruction

namespace Conservative

def contents (l : List T) : Set T := {t | t ∈ l}

theorem contents_finite (l : List T) : (contents l).Finite := by
  classical
  have e : contents l = (l.toFinset : Set T) := by ext t; simp [contents]
  rw [e]
  exact l.toFinset.finite_toSet

noncomputable def step {S : Signature.{0}} (a : Algebra S A)
    (st : List (Term S) × List (Term S)) (x : Term S) :
    List (Term S) × List (Term S) :=
  open Classical in
  let seen := st.1 ++ [x]
  (seen, if x ∈ Reconstruction.output a (contents st.2) then st.2 else seen)

noncomputable def run {S : Signature.{0}} (a : Algebra S A)
    (xs : List (Term S)) : List (Term S) × List (Term S) :=
  xs.foldl (step a) ([],[])

noncomputable def learner {S : Signature.{0}} (a : Algebra S A) (xs : List (Term S)) :
    List (Term S) := (run a xs).2

theorem run_seen {S : Signature.{0}} (a : Algebra S A) (xs : List (Term S)) :
    (run a xs).1 = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [run,List.foldl_append]
    change (run a xs).1 ++ [x] = xs ++ [x]
    rw [ih]

theorem learner_append {S : Signature.{0}} (a : Algebra S A) (xs : List (Term S))
    (x : Term S) :
    open Classical in
    learner a (xs++[x]) =
      if x ∈ Reconstruction.output a (contents (learner a xs)) then learner a xs else xs++[x] := by
  classical
  unfold learner
  rw [run,List.foldl_append]
  change (step a (run a xs) x).2 = _
  simp [step,run_seen a xs]

theorem learner_subset {S : Signature.{0}} (a : Algebra S A) (xs : List (Term S)) :
    contents (learner a xs) ⊆ contents xs := by
  classical
  induction xs using List.reverseRecOn with
  | nil => exact fun _ h => h
  | append_singleton l x ih =>
    rw [learner_append]
    split
    · exact ih.trans (fun _ hm => List.mem_append_left _ hm)
    · exact Set.Subset.rfl

theorem seen_subset_hypothesis {S : Signature.{0}} (a : Algebra S A) (xs : List (Term S)) :
    contents xs ⊆ Reconstruction.output a (contents (learner a xs)) := by
  classical
  induction xs using List.reverseRecOn with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | append_singleton l x ih =>
    rw [learner_append]
    split
    · rename_i hx
      intro t ht
      rcases List.mem_append.mp ht with hp | hp
      · exact ih hp
      · exact (List.mem_singleton.mp hp).symm ▸ hx
    · exact Reconstruction.data_in_output a (contents (l++[x]))

theorem textPrefix_succ {t : Nat → T} (n : Nat) :
    textPrefix t (n+1) = textPrefix t n ++ [t n] := by
  unfold textPrefix
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem textPrefix_in_target {t : Nat → T} {L : Set T} (ht : IsText L t) (n : Nat) :
    contents (textPrefix t n) ⊆ L := by
  intro x hx
  obtain ⟨i,he⟩ := List.mem_ofFn.mp hx
  exact (ht x).mpr ⟨i.val,he⟩

theorem all_sample_seen {t : Nat → T} {L K : Set T}
    (ht : IsText L t) (hK : K.Finite) (hKL : K ⊆ L) :
    ∃ N, ∀ n ≥ N, K ⊆ contents (textPrefix t n) := by
  classical
  letI : Fintype K := hK.fintype
  have hx (x : K) : ∃ j, t j = x.val := (ht _).mp (hKL x.property)
  choose j hj using hx
  refine ⟨1+∑ x : K,j x,?_⟩
  intro n hn x hx'
  let y : K := ⟨x,hx'⟩
  have hb : j y ≤ ∑ z : K,j z :=
    Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
  exact List.mem_ofFn.mpr ⟨⟨j y,by omega⟩,hj y⟩

theorem conservative_txtEx {S : Signature.{0}} (a : Algebra S A)
    {L : Set (Term S)} (hsub : HSubstitutable a L)
    {K : Set (Term S)} (hK : CharSample (Reconstruction.output a) id L K) :
    TxtExOn (learner a) (fun l => Reconstruction.output a (contents l)) L := by
  classical
  intro t ht
  obtain ⟨N,hN⟩ := all_sample_seen ht hK.1 hK.2.1
  let ep (n : Nat) := learner a (textPrefix t n)
  have hstep (n : Nat) :
      ep (n+1) = if t n ∈ Reconstruction.output a (contents (ep n))
        then ep n else textPrefix t (n+1) := by
    dsimp only [ep]
    conv_lhs => rw [textPrefix_succ]
    rw [learner_append,textPrefix_succ]
  have hSound (n : Nat) : Reconstruction.output a (contents (ep n)) ⊆ L :=
    Reconstruction.sound hsub ((learner_subset a _).trans (textPrefix_in_target ht n))
  by_cases hLate : ∃ n ≥ N, t n ∉ Reconstruction.output a (contents (ep n))
  · obtain ⟨n,hn,hmiss⟩ := hLate
    have hcorrect : Reconstruction.output a (contents (ep (n+1))) = L := by
      rw [hstep n,if_neg hmiss]
      exact hK.2.2 _ (contents_finite _) (hN _ (by omega)) (textPrefix_in_target ht _)
    refine ⟨ep (n+1),hcorrect,n+1,?_⟩
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      change ep (m+1) = ep (n+1)
      rw [hstep m,show ep m = ep (n+1) from ih,hcorrect,
        if_pos ((ht _).mpr ⟨m,rfl⟩)]
  · have hfix : ∀ m ≥ N, ep m = ep N := by
      intro m hm
      induction m,hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        have hx : t m ∈ Reconstruction.output a (contents (ep m)) :=
          not_not.mp (fun hn => hLate ⟨m,hm,hn⟩)
        rw [hstep m,if_pos hx,ih]
    refine ⟨ep N,Set.Subset.antisymm (hSound N) ?_,N,fun n hn => hfix n hn⟩
    intro x hx
    obtain ⟨j,rfl⟩ := (ht x).mp hx
    let m := max N (j+1)
    have hj : j < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hm : m ≥ N := le_max_left _ _
    have hx' : t j ∈ contents (textPrefix t m) := List.mem_ofFn.mpr ⟨⟨j,hj⟩,rfl⟩
    have hcorrect := seen_subset_hypothesis a _ hx'
    change t j ∈ Reconstruction.output a (contents (ep m)) at hcorrect
    rwa [hfix m hm] at hcorrect

theorem behavioral_correct {S : Signature.{0}} (a : Algebra S A)
    {L K : Set (Term S)} {t : Nat → Term S} (ht : IsText L t)
    (hK : CharSample (Reconstruction.output a) id L K) :
    ∃ N, ∀ n ≥ N, Reconstruction.output a (contents (textPrefix t n)) = L := by
  obtain ⟨N,hN⟩ := all_sample_seen ht hK.1 hK.2.1
  exact ⟨N,fun n hn => hK.2.2 _ (contents_finite _) (hN _ hn) (textPrefix_in_target ht _)⟩

theorem conservative_identifies {S : Signature.{0}} {A : Type}
    [Finite S.Symbol] [Fintype A] (a : Algebra S A) {L : Set (Term S)}
    (hR : Regular L) (hsub : HSubstitutable a L) :
    TxtExOn (learner a) (fun l => Reconstruction.output a (contents l)) L := by
  classical
  letI : Fintype S.Symbol := Fintype.ofFinite _
  obtain ⟨Q,iq,g,hg⟩ := hR
  letI : Fintype Q := iq
  let r := (Finset.univ : Finset S.Symbol).sup S.arity
  have hr : ∀ q f cs, g.rule q f cs → S.arity f ≤ r :=
    fun _ f _ _ => Finset.le_sup (Finset.mem_univ f)
  have hs : HSubstitutable a g.lang := hg.symm ▸ hsub
  obtain ⟨K,hK,_,_,_⟩ := g.characteristic_sample_bound a r hr hs
  exact conservative_txtEx a hsub (hg ▸ hK)

end Conservative
end P10
