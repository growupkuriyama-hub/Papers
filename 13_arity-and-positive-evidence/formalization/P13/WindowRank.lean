import P13.LocalChangeWord
import P13.ImageDescent

/-! A window rank is the least image size among actual attainable
short positive interval changes in the window. This is not a
minimum over unrelated words of the same type. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N S : Type*} {G : BinaryCFG N A} [Semigroup S] {X : N}

namespace ParseChange
variable {p : Parse G X} {l r : ℕ}

theorem factor_nonempty (d : ParseChange p l r) (h : l<r) (hr : r≤p.yield.length) :
    d.factor≠[] := by
  cases hs : d.edits with
  | nil =>
    intro h0
    have hLen := congrArg List.length h0
    simp only [factor,hs,List.map_nil,renderEdits,List.length_drop,List.length_take,
      Nat.min_eq_left hr,List.length_nil] at hLen
    omega
  | cons e es =>
    intro h0
    have hLen := congrArg List.length h0
    simp only [factor,hs,List.map_cons,renderEdits,locatedEdit,List.length_append,List.length_nil] at hLen
    have hPos : 0<(e.2.word true).length := List.length_pos_iff.mpr e.2.2.after.yield_ne_nil
    omega

def positiveFactor (d : ParseChange p l r) (h : l<r) (hr : r≤p.yield.length) : PosWord A :=
  ⟨FreeMonoid.ofList d.factor,fun he => d.factor_nonempty h hr (congrArg FreeMonoid.toList he)⟩

end ParseChange

/-- A witnessed short change inside a specified closed choice of
source-window endpoints. The changed interval is nonempty. -/
structure WindowChange (p : Parse G X) (lo hi budget : ℕ) where
  l : ℕ
  r : ℕ
  ge : lo≤l
  lt : l<r
  le : r≤hi
  fit : r≤p.yield.length
  change : ParseChange p l r
  short : change.factor.length≤budget

namespace WindowChange
variable {p : Parse G X} {lo hi budget : ℕ}

def word (w : WindowChange p lo hi budget) : PosWord A :=
  w.change.positiveFactor w.lt w.fit

noncomputable def imageRank (s : PosWord A →ₙ* S) (w : WindowChange p lo hi budget) : ℕ :=
  (ImageReturn.image (s w.word : WithOne S)).ncard

/-- There is at least one actual short change whenever a single
unchanged positive interval fits the budget. -/
theorem nonempty_of_unchanged {l r : ℕ} (hl : lo≤l) (h : l<r) (hr : r≤hi)
    (hfit : r≤p.yield.length) (hSize : r-l≤budget) :
    Nonempty (WindowChange p lo hi budget) := by
  refine ⟨⟨l,r,hl,h,hr,hfit,ParseChange.unchanged p l r,?_⟩⟩
  simpa only [ParseChange.unchanged,ParseChange.factor,List.map_nil,renderEdits,
    List.length_drop,List.length_take,Nat.min_eq_left hfit] using hSize

/-- Choose an actual change attaining the minimum. The minimum
is no larger than any other attainable short change, including
ones with longer original intervals. -/
theorem exists_min_rank (s : PosWord A →ₙ* S) (h : Nonempty (WindowChange p lo hi budget)) :
    ∃ w : WindowChange p lo hi budget, ∀ v : WindowChange p lo hi budget, w.imageRank s≤v.imageRank s := by
  classical
  obtain ⟨w⟩ := h
  let R (n : ℕ) := ∃ w : WindowChange p lo hi budget, w.imageRank s=n
  have he : ∃ n, R n := ⟨w.imageRank s,w,rfl⟩
  obtain ⟨u,hu⟩ := Nat.find_spec he
  exact ⟨u,fun v => hu ▸ Nat.find_min' he ⟨v,rfl⟩⟩

end WindowChange
end P13.OneHole
