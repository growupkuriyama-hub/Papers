import P11.TreeCuts
import Mathlib.Data.List.Permutation

namespace P11.GroundTrees
namespace MarkerSearch

universe u
variable {M : Type u}

/-- Associate each marker with one edge address. Repetition of an address
    is intentional: several markers may form a chain on that edge. -/
def place (ps : List Address) : List M → List (List (M × Address))
  | [] => [[]]
  | m :: ms => ps.flatMap fun p => (place ps ms).map (List.cons (m,p))

theorem mem_place (ps : List Address) (ms : List M) (xs : List (M × Address)) :
    xs ∈ place ps ms ↔ xs.map Prod.fst = ms ∧ ∀ x ∈ xs, x.2 ∈ ps := by
  induction ms generalizing xs with
  | nil => cases xs <;> simp [place]
  | cons m ms ih =>
    cases xs with
    | nil => simp [place]
    | cons x xs =>
      rcases x with ⟨a,p⟩
      simp only [place,List.mem_flatMap,List.mem_map,List.cons.injEq, Prod.mk.injEq,
        List.map_cons,List.mem_cons,Prod.fst]
      constructor
      · rintro ⟨q,hq,ys,hy,⟨rfl,rfl⟩,rfl⟩
        obtain ⟨hms,hps⟩ := (ih _).mp hy
        exact ⟨⟨rfl,hms⟩,fun x hx => hx.elim (fun h => by simpa [h] using hq) (hps x)⟩
      · rintro ⟨⟨rfl,hms⟩,hp⟩
        exact ⟨p,hp _ (Or.inl rfl),xs,(ih _).mpr ⟨hms,fun x hx => hp x (Or.inr hx)⟩,
          ⟨rfl,rfl⟩,rfl⟩

theorem place_count (ps : List Address) (ms : List M) :
    (place ps ms).length = ps.length ^ ms.length := by
  induction ms with
  | nil => simp [place]
  | cons m ms ih =>
    simp [place,List.length_flatMap,List.map_const',ih,pow_succ']

/-- Global order records local stack order on any edge, including the
    stem (empty address). Different global interleavings can encode the
    same local orders; this bound deliberately counts all interleavings. -/
def allocations (t : Tree) (ms : List M) : List (List (M × Address)) :=
  ms.permutations.flatMap (place (positions t))

theorem mem_allocations (t : Tree) (ms : List M) (xs : List (M × Address)) :
    xs ∈ allocations t ms ↔
      (xs.map Prod.fst).Perm ms ∧ ∀ x ∈ xs, ∃ s, atAddress t x.2 = some s := by
  simp only [allocations,List.mem_flatMap,mem_place,List.mem_permutations,positions_spec]
  exact ⟨fun ⟨ys,hy,he,h⟩ => ⟨he.symm ▸ hy,h⟩,
    fun ⟨h,hp⟩ => ⟨xs.map Prod.fst,h,rfl,hp⟩⟩

theorem allocations_count (t : Tree) (ms : List M) :
    (allocations t ms).length =
      Nat.factorial ms.length * (positions t).length ^ ms.length := by
  rw [allocations,List.length_flatMap]
  have he : (ms.permutations.map (fun l => (place (positions t) l).length)) =
      ms.permutations.map (fun _ => (positions t).length ^ ms.length) := by
    apply List.map_congr_left
    intro l hl
    rw [place_count, (List.mem_permutations.mp hl).length_eq]
  rw [he,List.map_const',List.sum_replicate_nat,List.length_permutations]

/-- Markers prescribed by the operand profile: one entry and k exits
    for each operand of parameter rank k. Operand identifiers are the
    positions in the profile, supplied by the caller. -/
inductive Marker
  | entry (operand : Nat)
  | exit (operand slot : Nat)
  deriving DecidableEq

def markers (profile : List Nat) (offset : Nat := 0) : List Marker :=
  match profile with
  | [] => []
  | k :: ks => .entry offset :: ((List.range k).map (.exit offset) ++ markers ks (offset+1))

theorem markers_count (ks : List Nat) (off : Nat) :
    (markers ks off).length = ks.length + ks.sum := by
  induction ks generalizing off with
  | nil => rfl
  | cons k ks ih => simp [markers,ih]; omega

theorem markers_count_le (ks : List Nat) (off k : Nat) (hk : ∀ j ∈ ks, j ≤ k) :
    (markers ks off).length ≤ ks.length * (k+1) := by
  induction ks generalizing off with
  | nil => simp [markers]
  | cons a ks ih =>
    have ha := hk a List.mem_cons_self
    have h := ih (off+1) (fun j hj => hk j (List.mem_cons_of_mem _ hj))
    simp only [markers,List.length_cons,List.length_append,List.length_map,List.length_range,
      Nat.add_mul,Nat.one_mul]
    omega

end MarkerSearch
end P11.GroundTrees
