import P13.PowerTransfer
import P11.LowerCodeWords

/-! Local geometry of collecting powers. An observed original
fourth power licenses repeated transfers, even if the intermediate
items of the positive text do not pass the tests. -/
namespace P13.MCFG.Record

open P11.FixedTyping
open P11.FixedTyping.LowerCodeWords (len_pow)

variable {A S : Type*} [Semigroup S]

theorem move_one_copy {L : Set (Word A)} {s : PosWord A →ₙ* S} (hL : SubTwo L s)
    (a : PosWord A) (ha : s a*s a=s a)
    (hocc : ∃ l r : Word A, l*a.val^4*r∈L) (Y : PosWord A) (p q : ℕ) :
    WordDist L (a.val^(p+1)*Y.val*a.val^(q+2)) (a.val^(p+2)*Y.val*a.val^(q+1)) := by
  have h := ((move_idempotent_powers hL a ha hocc Y).append_left (a.val^p)).append_right (a.val^q)
  have hleft : a.val^p*(a.val*Y.val*a.val^2)*a.val^q =
      a.val^(p+1)*Y.val*a.val^(q+2) := by
    rw [pow_succ a.val p,Nat.add_comm q 2,pow_add a.val 2 q]
    simp only [mul_assoc]
  have hright : a.val^p*(a.val^2*Y.val*a.val)*a.val^q =
      a.val^(p+2)*Y.val*a.val^(q+1) := by
    rw [pow_add a.val p 2,pow_succ' a.val q]
    simp only [mul_assoc]
  rw [hleft,hright] at h
  exact h

/-- Move exactly m full copies from a donor to its head, retaining
q+1 positive copies at the donor and an unchanged positive gap. -/
theorem collect_copies {L : Set (Word A)} {s : PosWord A →ₙ* S} (hL : SubTwo L s)
    (a : PosWord A) (ha : s a*s a=s a)
    (hocc : ∃ l r : Word A, l*a.val^4*r∈L) (Y : PosWord A) (p q m : ℕ) :
    WordDist L (a.val^(p+1)*Y.val*a.val^(q+m+1)) (a.val^(p+m+1)*Y.val*a.val^(q+1)) := by
  induction m generalizing p with
  | zero => simpa only [Nat.add_zero] using WordDist.refl (L:=L) (a.val^(p+1)*Y.val*a.val^(q+1))
  | succ m ih =>
    have h := move_one_copy hL a ha hocc Y p (q+m)
    have h' := ih (p+1)
    have hSrc : q+(m+1)+1=q+m+2 := by omega
    have hMid : p+2=p+1+1 := by omega
    have hDst : p+(m+1)+1=p+1+m+1 := by omega
    rw [hSrc,hDst]
    rw [hMid] at h
    exact h.trans h'

theorem collect_preserves_length (a : Word A) (Y : Word A) (p q m : ℕ) :
    (a^(p+1)*Y*a^(q+m+1)).length=(a^(p+m+1)*Y*a^(q+1)).length := by
  simp only [FreeMonoid.length_mul,len_pow,Nat.mul_add]
  omega

/-- An enlarged head, containing only the first original copy and
copies collected from the unmarked part of its run, fits back
inside the original run. At least four original copies follow it. -/
theorem head_has_margin (a : Word A) {n m : ℕ} (h : m+5≤n) :
    ∃ tail : ℕ, 4≤tail ∧ a^n=a^(m+1)*a^tail := by
  refine ⟨n-(m+1),by omega,?_⟩
  rw [←pow_add]
  congr 1
  omega

/-- A stretch in the original run: keep at least one full copy and
leave fragments in place. The fragment may be empty. -/
structure Donor (A : Type*) where
  fragment : Word A
  keepExtra : ℕ
  moved : ℕ

def Donor.spell (a : Word A) (raw : Bool) (d : Donor A) : Word A :=
  d.fragment * a^(d.keepExtra + (if raw then d.moved else 0)+1)

def donorLine (a : Word A) (raw : Bool) (donors : List (Donor A)) : Word A :=
  (donors.map (Donor.spell a raw)).prod

private theorem nonempty_mul_from_left (p : PosWord A) (x : Word A) :
    p.val*x≠1 := by
  intro h
  have hlen := congrArg FreeMonoid.length h
  simp only [FreeMonoid.length_mul,FreeMonoid.length_one] at hlen
  exact p.property (FreeMonoid.length_eq_zero.mp (by omega))

/-- Collect all the movable copies from a row of donors in their
actual order. The positive prefix following the head can be the
unmoved marked copies; it keeps every later gap positive even if
later fragments are empty. No independent test is needed during
transfers. -/
theorem gather_donors {L : Set (Word A)} {s : PosWord A →ₙ* S} (hL : SubTwo L s)
    (a : PosWord A) (ha : s a*s a=s a)
    (hocc : ∃ l r : Word A, l*a.val^4*r∈L)
    (passed : PosWord A) (p : ℕ) (ds : List (Donor A)) :
    WordDist L (a.val^(p+1)*passed.val*donorLine a.val true ds)
      (a.val^(p+(ds.map Donor.moved).sum+1)*passed.val*donorLine a.val false ds) := by
  induction ds generalizing p passed with
  | nil =>
    simpa only [List.map_nil,List.sum_nil,Nat.add_zero] using
      WordDist.refl (L:=L) (a.val^(p+1)*passed.val*donorLine a.val false [])
  | cons d ds ih =>
    let Y : PosWord A := ⟨passed.val*d.fragment,nonempty_mul_from_left passed d.fragment⟩
    let further : PosWord A := ⟨Y.val*a.val^(d.keepExtra+1),
      nonempty_mul_from_left Y (a.val^(d.keepExtra+1))⟩
    have hOne := (collect_copies hL a ha hocc Y p d.keepExtra d.moved).append_right
      (donorLine a.val true ds)
    have hKeep : WordDist L (a.val^(p+1)*passed.val*donorLine a.val true (d::ds))
        (a.val^(p+d.moved+1)*further.val*donorLine a.val true ds) := by
      simpa only [Y,further,donorLine,List.map_cons,List.prod_cons,Donor.spell,
        if_true,mul_assoc] using hOne
    have hRest := ih further (p+d.moved)
    have hDone := hKeep.trans hRest
    simpa only [Y,further,donorLine,List.map_cons,List.prod_cons,List.sum_cons,Donor.spell,
      if_false,Nat.add_zero,Nat.add_assoc,mul_assoc] using hDone

theorem donorLine_length (a : Word A) (ds : List (Donor A)) :
    (donorLine a true ds).length =
      (donorLine a false ds).length+a.length*(ds.map Donor.moved).sum := by
  induction ds with
  | nil => simp [donorLine]
  | cons d ds ih =>
    simp only [donorLine,List.map_cons,List.prod_cons,FreeMonoid.length_mul,Donor.spell,
      if_true,if_false,Bool.false_eq_true,Nat.add_zero,len_pow,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

theorem gather_preserves_length (a : Word A) (p : ℕ) (passed : Word A) (ds : List (Donor A)) :
    (a^(p+1)*passed*donorLine a true ds).length =
      (a^(p+(ds.map Donor.moved).sum+1)*passed*donorLine a false ds).length := by
  simp only [FreeMonoid.length_mul,len_pow,Nat.mul_add,donorLine_length]
  omega

end P13.MCFG.Record
