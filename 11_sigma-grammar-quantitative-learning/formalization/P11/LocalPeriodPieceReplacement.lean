import P11.LocalPeriodPositiveRepresentative
import P11.LocalPeriodPrefixJumps

/-! Cover and shorten a transient yield without changing the
source derivation used to observe any of the local powers. -/

namespace P11.FixedTyping.LocalPeriod

open FreeMonoid

variable {A M : Type*} [Monoid M] {L : Set (FreeMonoid A)}

/-- The already shortened pieces are not used to prove bounds on
later pieces. Every oracle call receives the original word with
the designated factor at its original occurrence. -/
theorem replace_fixed_pieces (s : FreeMonoid A →* M) (ps : List (List A)) (tail left : List A)
    (C : ℕ) (hOracle : ∀ u∈ps, ∀ l r, left++ps.flatten++tail=l++u++r →
      ∃ w : List A, w≠[] ∧ w.length≤C ∧
        s (ofList w)=s (ofList u) ∧ WordDist L (ofList u) (ofList w)) :
    ∃ v : List A, (v=[] ↔ ps=[]) ∧ v.length≤ps.length*C ∧
      s (ofList v)=s (ofList ps.flatten) ∧ WordDist L (ofList ps.flatten) (ofList v) := by
  induction ps generalizing left with
  | nil => exact ⟨[],by simp,Nat.zero_le _,rfl,WordDist.refl _⟩
  | cons u us ih =>
    obtain ⟨w,hn,hl,ht,hd⟩ := hOracle u List.mem_cons_self left (us.flatten++tail)
      (by simp only [List.flatten_cons,List.append_assoc])
    have hCall : ∀ a∈us, ∀ l r,
        (left++u)++us.flatten++tail=l++a++r →
        ∃ w : List A, w≠[] ∧ w.length≤C ∧
          s (ofList w)=s (ofList a) ∧ WordDist L (ofList a) (ofList w) := by
      intro a ha l r h
      apply hOracle a (List.mem_cons_of_mem _ ha) l r
      simpa only [List.flatten_cons,List.append_assoc] using h
    obtain ⟨v,_,hv,htv,hdv⟩ := ih (left++u) hCall
    refine ⟨w++v,by simp [hn],?_,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rw [List.flatten_cons,ofList_append,ofList_append,map_mul,map_mul,ht,htv]
    · simpa only [List.flatten_cons,ofList_append] using
        (hd.append_right (ofList us.flatten)).trans (hdv.append_left (ofList w))

/-- A positive common exponent for the fresh-identity monoid
also works in every local corner, although the corner identity
need not be the fresh global identity. -/
theorem corner_power_of_uniform {S : Type*} [Semigroup S] {e : S} (he : e*e=e)
    {r : ℕ} (hr : 0<r) (hid : ∀ x : WithOne S, x^r*x^r=x^r) :
    letI := Corner.monoid e he
    ∀ x : Corner e, x^r*x^r=x^r := by
  letI := Corner.monoid e he
  intro x
  have h (k : ℕ) : (((x^(k+1)).val : S) : WithOne S)=(x.val : WithOne S)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ x (k+1),Corner.val_mul he,WithOne.coe_mul,ih,pow_succ (x.val : WithOne S) (k+1)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  apply Subtype.ext
  apply WithOne.coe_inj.mp
  simp only [Corner.val_mul he,WithOne.coe_mul,h]
  exact hid _

end P11.FixedTyping.LocalPeriod
