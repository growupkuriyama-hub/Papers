import P13.DiagonalCollect
import P13.DiagonalSiteShortness

/-! The literal batch word and its collected representative have
the same value because the base idempotent absorbs the installed
value on both sides. Distributional equivalence alone would not
justify preservation of the independent type. -/
namespace P13.OneHole
open P11.FixedTyping

variable {W M : Type*} [Monoid W] [Monoid M]

theorem absorbed_pow_right {e x : M} (h : x*e=x) (n : ℕ) : x*e^n=x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,←mul_assoc,ih,h]

theorem absorbed_pow_left {e x : M} (h : e*x=x) (n : ℕ) : e^n*x=x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,ih,h]

theorem collected_batch_type (s : W →* M) (a w : W) (p : ℕ) (ds : List ℕ)
    (hl : s a*s w=s w) :
    s (collectedBatch a w p ds)=(s w)^(ds.length+1) := by
  induction ds using List.reverseRecOn with
  | nil =>
    simp only [collectedBatch,List.foldl_nil,List.length_nil,Nat.zero_add,pow_one,map_mul,map_pow]
    exact absorbed_pow_left hl p
  | append_singleton ds d ih =>
    simp only [collectedBatch,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.length_append,List.length_singleton,map_mul,map_pow]
    change s (collectedBatch a w p ds)*(s a)^(d-p)*s w=(s w)^(ds.length+1+1)
    rw [ih,mul_assoc,absorbed_pow_left hl]
    exact (pow_succ _ _).symm

theorem collected_form_type (s : W →* M) (a w : W) (n : ℕ) {m : ℕ} (hm : 0<m)
    (h : s a*s w=s w) :
    s (a^n*w^m)=(s w)^m := by
  rw [map_mul,map_pow,map_pow]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ',←mul_assoc,absorbed_pow_left h]

end P13.OneHole
