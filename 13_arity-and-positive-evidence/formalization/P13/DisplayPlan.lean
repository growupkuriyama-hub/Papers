import P13.ShortChangeContext
import P13.ExchangeComplete

/-! A finite sequence of actual guarded site changes with short
intervening actual gap changes. The witnesses compose at their
original cut coordinates. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}

/-- There are n+1 sites and n gaps. The total coordinate
functions are used only within this explicit bound. -/
structure DisplayPlan (p : Parse G X) (z : Word A) (n : ℕ) where
  left : ℕ→ℕ
  right : ℕ→ℕ
  site : ∀ i, i≤n → ParseChange p (left i) (right i)
  gap : ∀ i, i<n → ParseChange p (right i) (left (i+1))
  middle : ℕ→Word A
  site_eq : ∀ i (hi : i≤n), FreeMonoid.ofList (site i hi).factor=z
  gap_eq : ∀ i (hi : i<n), FreeMonoid.ofList (gap i hi).factor=middle i
  site_order : ∀ i≤n, left i≤right i
  gap_order : ∀ i<n, right i≤left (i+1)

namespace DisplayPlan
variable {z : Word A} {n : ℕ} (P : DisplayPlan p z n)

def subgaps (i k : ℕ) := (List.range' i k).map P.middle

/-- The taking/dropping convention in Exchange uses the same
factors as the consecutive index interval. -/
theorem subgaps_take_drop {i j : ℕ} (hi : i≤j) (hj : j≤n) :
    ((P.subgaps 0 n).take j).drop i=P.subgaps i (j-i) := by
  unfold subgaps
  rw [←List.map_take,←List.map_drop]
  congr 1
  have ha : List.range' 0 n=List.range' 0 j++List.range' j (n-j) := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hj] using
      (List.range'_append_1 (s:=0) (m:=j) (n:=n-j)).symm
  have hb : List.range' 0 j=List.range' 0 i++List.range' i (j-i) := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hi] using
      (List.range'_append_1 (s:=0) (m:=i) (n:=j-i)).symm
  have ht : (List.range' 0 j++List.range' j (n-j)).take j=List.range' 0 j := by
    simpa only [List.length_range'] using
      (List.take_left : (List.range' 0 j++List.range' j (n-j)).take (List.range' 0 j).length=List.range' 0 j)
  have hd : (List.range' 0 i++List.range' i (j-i)).drop i=List.range' i (j-i) := by
    simpa only [List.length_range'] using
      (List.drop_left : (List.range' 0 i++List.range' i (j-i)).drop (List.range' 0 i).length=List.range' i (j-i))
  rw [ha,ht,hb,hd]

theorem left_le_right {i k : ℕ} (h : i+k≤n) : P.left i≤P.right (i+k) := by
  induction k with
  | zero => exact P.site_order i h
  | succ k ih =>
    exact (ih (by omega)).trans ((P.gap_order (i+k) (by omega)).trans (P.site_order (i+k+1) h))

/-- Every consecutive segment of the display is an actual change
on its own original interval, including its two end sites. -/
theorem segment (i k : ℕ) (h : i+k≤n) :
    ∃ d : ParseChange p (P.left i) (P.right (i+k)),
      FreeMonoid.ofList d.factor=displayed z (P.subgaps i k) := by
  induction k generalizing i with
  | zero =>
    have h0 : i≤n := by omega
    exact ⟨P.site i h0,by simpa only [subgaps,List.range'_zero,List.map_nil,displayed,List.prod_nil,one_mul] using P.site_eq i h0⟩
  | succ k ih =>
    have hi : i<n := by omega
    have hIK : i+1+k≤n := by omega
    obtain ⟨tail,ht⟩ := ih (i+1) hIK
    have hsi := P.site_order i hi.le
    have hgi := P.gap_order i hi
    have hLi : P.left i≤P.left (i+1) := hsi.trans hgi
    let first := (P.site i hi.le).append (P.gap i hi) hsi hgi
    let all := first.append tail hLi (P.left_le_right hIK)
    have hAt : i+1+k=i+(k+1) := by omega
    have hAll : FreeMonoid.ofList all.factor=displayed z (P.subgaps i (k+1)) := by
      rw [show all.factor=first.factor++tail.factor from ParseChange.factor_append first tail hLi (P.left_le_right hIK),
        show first.factor=(P.site i hi.le).factor++(P.gap i hi).factor from
          ParseChange.factor_append (P.site i hi.le) (P.gap i hi) hsi hgi,
        FreeMonoid.ofList_append,FreeMonoid.ofList_append,P.site_eq,P.gap_eq,ht]
      simp only [displayed,subgaps,List.range'_succ,List.map_cons,List.prod_cons,mul_assoc]
    have cast_factor {l r r' : ℕ} (h : r=r') (d : ParseChange p l r) :
        (h ▸ d : ParseChange p l r').factor=d.factor := by cases h; rfl
    let e : P.right (i+1+k)=P.right (i+(k+1)) := congrArg P.right hAt
    refine ⟨e ▸ all,?_⟩
    rw [cast_factor e all,hAll]

end DisplayPlan
end P13.OneHole
