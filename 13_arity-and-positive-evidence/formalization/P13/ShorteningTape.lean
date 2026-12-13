import P13.GroupedWidthBlocks

/-! A row of consecutive actual shortenings. Joined colour values
are the product of the adjacent colours, including for chunks that
skip arbitrarily many original cuts. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T]

structure ShorteningTape (p : Parse G X) (n : ℕ) where
  cut : ℕ → ℕ
  block : ∀ i<n, ShortBlock p (cut i) (cut (i+1))

namespace ShorteningTape
variable {n : ℕ} (q : ShorteningTape p n)

def chunk (i : ℕ) : ∀ k, i+k+1≤n → ShortBlock p (q.cut i) (q.cut (i+k+1))
  | 0,h => q.block i (by omega)
  | k+1,h => (chunk i k (by omega)).join (q.block (i+k+1) (by omega))

noncomputable def entry (t : PosWord A →ₙ* T) (i : ℕ) : WithOne T×WithOne T := by
  classical
  exact if h : i<n then (q.block i h).colours t else 1

noncomputable def walk (t : PosWord A →ₙ* T) (i k : ℕ) : WithOne T×WithOne T :=
  ((List.range' i k).map (q.entry t)).prod

theorem walk_add (t : PosWord A →ₙ* T) (i j k : ℕ) :
    q.walk t i (j+k)=q.walk t i j*q.walk t (i+j) k := by
  rw [walk,walk,walk,←List.range'_append_1,List.map_append,List.prod_append]

theorem colour_one (t : PosWord A →ₙ* T) (i : ℕ) (hi : i<n) :
    q.walk t i 1=(q.block i hi).colours t := by
  simp [walk,entry,hi]

theorem chunk_colours (t : PosWord A →ₙ* T) (i k : ℕ) (h : i+k+1≤n) :
    (q.chunk i k h).colours t=q.walk t i (k+1) := by
  induction k with
  | zero => exact (q.colour_one t i (by omega)).symm
  | succ k ih =>
    rw [show (q.chunk i (k+1) h)= (q.chunk i k (by omega)).join (q.block (i+k+1) (by omega)) by rfl,
      ShortBlock.joined_colours,ih,show k+1+1=(k+1)+1 by rfl,
      q.walk_add t i (k+1) 1,q.colour_one t (i+(k+1)) (by omega)]
    rfl

theorem cuts_mono {i j : ℕ} (h : i≤j) (hj : j≤n) : q.cut i≤q.cut j := by
  rcases lt_or_eq_of_le h with h | rfl
  · have hj' : i+(j-i-1)+1=j := by omega
    have hBlock := (q.chunk i (j-i-1) (by omega)).pos.le
    exact hj' ▸ hBlock
  · exact le_rfl

theorem walk_splits (t : PosWord A →ₙ* T) {i j k : ℕ} (hi : i≤j) (hj : j≤k) :
    q.walk t i (k-i)=q.walk t i (j-i)*q.walk t j (k-j) := by
  rw [show k-i=(j-i)+(k-j) by omega,q.walk_add,Nat.add_sub_of_le hi]

theorem block_for_interval (t : PosWord A →ₙ* T) {i j : ℕ} (h : i<j) (hj : j≤n) :
    ∃ b : ShortBlock p (q.cut i) (q.cut j), b.colours t=q.walk t i (j-i) := by
  have hEq : i+(j-i-1)+1=j := by omega
  let b := q.chunk i (j-i-1) (by omega)
  have hcast {r r' : ℕ} (hh : r=r') (d : ShortBlock p (q.cut i) r) :
      (hh ▸ d : ShortBlock p (q.cut i) r').colours t=d.colours t := by
    cases hh
    rfl
  refine ⟨congrArg q.cut hEq ▸ b,?_⟩
  rw [hcast]
  exact (q.chunk_colours t i (j-i-1) (by omega)).trans
    (congrArg (q.walk t i) (by omega))

end ShorteningTape
end P13.OneHole
