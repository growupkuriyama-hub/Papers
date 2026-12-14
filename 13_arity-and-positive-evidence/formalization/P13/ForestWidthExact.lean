import P13.ForestSmallWidth
import P13.ForestCompactFive
import P13.ForestCapChain
import P13.CornerCyclic

/-! The printed cutoff follows without the cited general factor-3
forest theorem. Large types use the factorial's room and a small
positive exponent. In the three small borderline sizes, either
the type semigroup is a group or each relevant corner exponent
is shorter than its cardinality. -/
namespace P13.OneHole

open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation P13.OneHole.ForestCut
variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [S : Semigroup T] [Fintype T]

theorem safe_width_for_compatible_group (t : PosWord A→ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p)) (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T))
    (hGrp : CompatibleGroup T) :
    ds.length≤(2*(Fintype.card T).factorial)^(3*(Fintype.card T)^2) := by
  obtain ⟨grp,hg⟩ := hGrp
  cases hg
  letI : Group T := grp
  exact safe_width_from_RamseyanHeight t C P hP hFit hOld hMinimal ds hOrder hSpan hSafe
    (group_RamseyanHeight (T×T))

theorem safe_width_cap (t : PosWord A→ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p)) (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T))
    (cap : ℕ) (hPos : 0 < cap) (hCap : cap≤Fintype.card T)
    (hChoice : ∀ e f : T,e*e=e → ∃ m,0 < m ∧ m≤cap ∧
      ((e*f*e : T) : WithOne T)^m*((e*f*e : T) : WithOne T)^m=((e*f*e : T) : WithOne T)^m) :
    ds.length≤(2*cap)^(5*(Fintype.card T)^2) := by
  by_contra h
  have hn : ds≠[] := fun he => h (by simp [he])
  obtain ⟨u,hBounds,hStates⟩ := tape_of_designated t C ds hn hOrder hSpan hFit hSafe
  have hLen : 0 < ds.length := List.length_pos_of_ne_nil hn
  obtain ⟨v⟩ := u.chain_with_exponent_cap t C hStates cap hPos hCap hChoice _
    (finite_pair_forest_five u t hLen) (Nat.lt_of_not_ge h)
  obtain ⟨d,hD,hPass⟩ := u.shortening_in_small_slot t C P hP v
    (hBounds v.i (v.lt.le.trans v.fit)).1 (hBounds v.j v.fit).2 hFit hOld
  exact (Nat.not_le_of_gt hD) (hMinimal d hPass)

theorem small_non_group_cutoff (n : ℕ) (hn : 2≤n) (hm : n<5) :
    (2*(n-1))^(5*n^2)≤(2*n.factorial)^(3*n^2) := by
  have h : n=2 ∨ n=3 ∨ n=4 := by omega
  rcases h with rfl|rfl|rfl <;> decide

/-- The exact numerical estimate of Lemma 5.7 for every finite
type semigroup, with no factorization-height premise. -/
theorem safe_width_printed_cutoff (t : PosWord A→ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p)) (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T)) :
    ds.length≤(2*(Fintype.card T).factorial)^(3*(Fintype.card T)^2) := by
  classical
  by_cases hSmall : Fintype.card T≤1
  · simp [no_designated_change_single_type t P hFit hOld hMinimal ds hSpan hSmall]
  by_cases hLarge : 5≤Fintype.card T
  · exact safe_width_for_large_types t C P hP hFit hOld hMinimal ds hOrder hSpan hSafe hLarge
  by_cases hGroup : CompatibleGroup T
  · exact safe_width_for_compatible_group t C P hP hFit hOld hMinimal ds hOrder hSpan hSafe hGroup
  let n := Fintype.card T
  have hn : 2≤n := by dsimp [n]; omega
  have hLt : n<5 := by dsimp [n]; omega
  have hPos : 0 < n-1 := by omega
  have hCap : n-1≤Fintype.card T := Nat.sub_le _ _
  have hChoice (e f : T) (he : e*e=e) :
      ∃ m,0 < m ∧ m≤n-1 ∧
        ((e*f*e : T) : WithOne T)^m*((e*f*e : T) : WithOne T)^m=((e*f*e : T) : WithOne T)^m := by
    obtain ⟨m,hm,hLt,hPow⟩ := (cyclic_or_short_corner_power e f he).resolve_left hGroup
    exact ⟨m,hm,Nat.le_pred_of_lt hLt,hPow⟩
  exact (safe_width_cap t C P hP hFit hOld hMinimal ds hOrder hSpan hSafe (n-1) hPos hCap hChoice).trans
    (small_non_group_cutoff n hn hLt)

end P13.OneHole
