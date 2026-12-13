import P13.WideForkCount
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Quantitative selection lemmas for a family of genuine sites.
Grouping is by finite labels/phases; neither the total set of
literal words nor any lengths have to be enumerated. -/
namespace P13.OneHole
open Finset

variable {K B : Type*}

theorem largest_key_group [Fintype K] [Nonempty K] [DecidableEq K]
    (key : B → K) (xs : List B) :
    ∃ k, xs.length≤Fintype.card K*(xs.filter (fun x => key x=k)).length := by
  classical
  let size (k : K) := (xs.filter (fun x => key x=k)).length
  obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset K) size univ_nonempty
  have hSum (ys : List B) : (∑ j : K, (ys.filter (fun x => key x=j)).length)=ys.length := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have hRec (j : K) : ((a::ys).filter (fun x => key x=j)).length =
          (ys.filter (fun x => key x=j)).length + if j=key a then 1 else 0 := by
        by_cases he : j=key a
        · subst j; simp
        · simp [he,Ne.symm he]
      simp only [hRec,sum_add_distrib,ih,sum_ite_eq',mem_univ,if_true,List.length_cons]
  refine ⟨k,?_⟩
  change xs.length≤Fintype.card K*size k
  calc
    _ = ∑ j : K,size j := (hSum xs).symm
    _ ≤ ∑ _ : K,size k := sum_le_sum (fun j hj => hk j hj)
    _ = _ := by simp [Nat.nsmul_eq_mul]

/-- Retain the first member of each consecutive pair, and retain
a final odd element. The omitted second member will buffer the
rounding on the two neighboring selected subtrees. -/
def alternate : List B → List B
  | [] => []
  | [x] => [x]
  | x::_::xs => x::alternate xs

theorem alternate_sublist (xs : List B) : (alternate xs).Sublist xs := by
  match xs with
  | [] => exact .slnil
  | [_] => exact List.Sublist.refl _
  | x::y::xs => exact (alternate_sublist xs |>.cons y).cons₂ x

theorem alternate_count (xs : List B) : xs.length≤2*(alternate xs).length := by
  match xs with
  | [] => change 0≤0; decide
  | [_] => change 1≤2; decide
  | x::_::xs =>
    have h := alternate_count xs
    simp only [alternate,List.length_cons]
    omega


/-- Keeping alternate intervals reserves the entire intervening
interval. This is a property of their original offsets; it does not
assume equal gaps or unchanged lengths after grafting. -/
theorem alternate_has_buffer (xs : List B) (lo hi : B→ℕ) (w : ℕ)
    (hord : xs.Pairwise (fun x y => hi x≤lo y))
    (hwidth : ∀ x∈xs, lo x+w≤hi x) :
    (alternate xs).Pairwise (fun x y => hi x+w≤lo y) := by
  match xs with
  | [] => exact .nil
  | [_] => exact .cons (by simp) .nil
  | x::y::ys =>
    obtain ⟨hx,hrest⟩ := List.pairwise_cons.mp hord
    obtain ⟨hy,hys⟩ := List.pairwise_cons.mp hrest
    apply List.pairwise_cons.mpr
    refine ⟨?_,alternate_has_buffer ys lo hi w hys (fun q hq => hwidth q (by simp [hq]))⟩
    intro v hv
    have ht := (alternate_sublist ys).subset hv
    have hxy := hx y (by simp)
    have hyv := hy v ht
    have hw := hwidth y (by simp)
    omega

end P13.OneHole
