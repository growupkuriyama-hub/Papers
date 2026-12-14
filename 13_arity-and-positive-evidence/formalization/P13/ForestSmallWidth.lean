import P13.ForestSmallChains
import P13.ForestCompactPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The small positive idempotent exponent is reused in the actual
parse witness. For sufficiently large type semigroups, this also
yields the manuscript's optional cutoff without a forest axiom. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation
open P13.OneHole.ForestCut

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

omit [Fintype T] in
theorem shortening_from_small_chain (t : PosWord A →ₙ* T)
    (C : Tests T) (P : Set T) (hP : P∈C) (e f : T) (he : e*e=e)
    (hs : e∈safeIdeal C) (x y : WithOne T) (hAccept : passes P x y e)
    (m : ℕ) (hm : 0 < m)
    (hpow : ((e*f*e : T) : WithOne T)^m*((e*f*e : T) : WithOne T)^m=
      ((e*f*e : T) : WithOne T)^m)
    {l r : ℕ}
    (v : ShortChain p l r (2*m+1))
    (hv : v.homogeneous t e f) :
    ∃ d : ParseChange p l r, d.factor.length<r-l ∧
      x*extendTyping t (FreeMonoid.ofList d.factor)*y ∈
        (fun z : T => (z : WithOne T)) '' P := by
  obtain ⟨k,hk,_,_,_,hPass⟩ := alternating_safe_at hP e f he
    (not_exposed_of_safe hs) x y hAccept m hm hpow
  refine ⟨v.replay false,?_,?_⟩
  · let n := 2*m-1
    have he : 2*m+1=n+2 := by dsimp only [n]; omega
    have cast_factor {i j : ℕ} (he : i=j) (w : ShortChain p l r i) :
        ((he ▸ w : ShortChain p l r j).replay false).factor=(w.replay false).factor := by
      cases he
      rfl
    have hh := (he ▸ v : ShortChain p l r (n+2)).replay_length_lt
    rwa [cast_factor] at hh
  · rw [v.replay_type_odd t e f hv,hk]
    exact hPass

theorem ShorteningTape.shortening_in_small_slot (t : PosWord A →ₙ* T)
    (C : Tests T) (P : Set T) (hP : P∈C)
    {n L R : ℕ} (q : ShorteningTape p n) (w : q.SmallSafeChain t C)
    (hLeft : L≤q.cut w.i) (hRight : q.cut w.j≤R) (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P) :
    ∃ d : ParseChange p L R, d.factor.length<R-L ∧
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P := by
  let l := q.cut w.i
  let r := q.cut w.j
  have hlr : l≤r := q.cuts_mono w.lt.le w.fit
  let pref := ParseChange.unchanged p L l
  let suff := ParseChange.unchanged p r R
  let x := extendTyping t (FreeMonoid.ofList pref.factor)
  let y := extendTyping t (FreeMonoid.ofList suff.factor)
  have old_split :
      (ParseChange.unchanged p L R).factor =
        pref.factor++(ParseChange.unchanged p l r).factor++suff.factor := by
    let old := (pref.append (ParseChange.unchanged p l r) hLeft hlr).append suff (hLeft.trans hlr) hRight
    calc
      _ = old.factor := rfl
      _ = _ := by simp only [old,ParseChange.factor_append]
  have hOld' : passes P x y w.e := by
    rw [old_split,FreeMonoid.ofList_append,FreeMonoid.ofList_append,map_mul,map_mul,w.oldType] at hOld
    exact hOld
  obtain ⟨d,hd,hPass⟩ := shortening_from_small_chain t C P hP w.e w.f w.idem w.safe x y hOld'
    w.m w.pos w.powerIdem w.chain w.homogeneous
  let new := (pref.append d hLeft hlr).append suff (hLeft.trans hlr) hRight
  have hn : new.factor=pref.factor++d.factor++suff.factor := by simp only [new,ParseChange.factor_append]
  refine ⟨new,?_,?_⟩
  · have ht₁ := ParseChange.unchanged_len p ((hlr.trans hRight).trans hFit : l≤p.yield.length) (l:=L)
    have ht₂ := ParseChange.unchanged_len p hFit (l:=r)
    rw [hn,List.length_append,List.length_append,ht₁,ht₂]
    omega
  · rw [hn,FreeMonoid.ofList_append,FreeMonoid.ofList_append,map_mul,map_mul]
    exact hPass

theorem safe_width_by_small_power (t : PosWord A→ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p))
    (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T)) :
    ds.length≤(2*Fintype.card T)^(7*(Fintype.card T)^2) := by
  by_contra h
  have hn : ds≠[] := fun he => h (by simp [he])
  obtain ⟨u,hBounds,hStates⟩ := tape_of_designated t C ds hn hOrder hSpan hFit hSafe
  have hLen : 0 < ds.length := List.length_pos_of_ne_nil hn
  obtain ⟨v⟩ := u.small_chain_from_tree t C hStates _ (finite_pair_forest_compact u t hLen) (Nat.lt_of_not_ge h)
  obtain ⟨d,hD,hPass⟩ := u.shortening_in_small_slot t C P hP v
    (hBounds v.i (v.lt.le.trans v.fit)).1 (hBounds v.j v.fit).2 hFit hOld
  exact (Nat.not_le_of_gt hD) (hMinimal d hPass)


theorem seventh_le_factorial_cube (n : ℕ) (hn : 5≤n) : (2*n)^7≤(2*n.factorial)^3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have ht : 2*(n+1)≤2*(2*n) := by omega
    have hp : (2:ℕ)^7≤(n+1)^3 :=
      (by decide : (2:ℕ)^7≤6^3).trans (Nat.pow_le_pow_left (by omega) 3)
    calc
      _ ≤ (2*(2*n))^7 := Nat.pow_le_pow_left ht 7
      _ = 2^7*(2*n)^7 := mul_pow _ _ _
      _ ≤ (n+1)^3*(2*n)^7 := Nat.mul_le_mul_right _ hp
      _ ≤ (n+1)^3*(2*n.factorial)^3 := Nat.mul_le_mul_left _ ih
      _ = ((n+1)*(2*n.factorial))^3 := (mul_pow _ _ _).symm
      _ = (2*(n+1).factorial)^3 := by rw [Nat.factorial_succ]; congr 1; ac_rfl

theorem forest_cutoff_comparison (n : ℕ) (hn : 5≤n) :
    (2*n)^(7*n^2)≤(2*n.factorial)^(3*n^2) := by
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (seventh_le_factorial_cube n hn) _

theorem safe_width_for_large_types (t : PosWord A→ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p))
    (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T))
    (hn : 5≤Fintype.card T) :
    ds.length≤(2*(Fintype.card T).factorial)^(3*(Fintype.card T)^2) :=
  (safe_width_by_small_power t C P hP hFit hOld hMinimal ds hOrder hSpan hSafe).trans
    (forest_cutoff_comparison _ hn)

theorem no_designated_change_single_type (t : PosWord A→ₙ* T) (P : Set T)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p)) (hSpan : ∀ b∈ds,L≤b.lo ∧ b.hi≤R)
    (hn : Fintype.card T≤1) : ds=[] := by
  letI := Fintype.card_le_one_iff_subsingleton.mp hn
  by_contra h
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil ds h
  have hBounds := hSpan b hb
  let pre := ParseChange.unchanged p L b.lo
  let post := ParseChange.unchanged p b.hi R
  let D := (pre.append b.block.edit hBounds.1 b.block.pos.le).append post
    (hBounds.1.trans b.block.pos.le) hBounds.2
  have hLR : L<R := hBounds.1.trans_lt (b.block.pos.trans_le hBounds.2)
  obtain ⟨x,hx,_⟩ := hOld
  let y := D.positiveFactor hLR hFit
  have hNew : extendTyping t (FreeMonoid.ofList D.factor)=(x : WithOne T) := by
    change extendTyping t y.val=(x : WithOne T)
    rw [extendTyping_pos,Subsingleton.elim (t y) x]
  have hm := hMinimal D ⟨x,hx,hNew.symm⟩
  have hL : b.lo≤p.yield.length := b.block.pos.le.trans (hBounds.2.trans hFit)
  have hD : D.factor.length=(b.lo-L)+b.block.edit.factor.length+(R-b.hi) := by
    dsimp only [D]
    rw [ParseChange.factor_append,ParseChange.factor_append,List.length_append,List.length_append]
    dsimp only [pre,post]
    rw [ParseChange.unchanged_len p hL,ParseChange.unchanged_len p hFit]
  have hs := b.block.shorter
  have hb' := b.block.pos
  omega

end P13.OneHole
