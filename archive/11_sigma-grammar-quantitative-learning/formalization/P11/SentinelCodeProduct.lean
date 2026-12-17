import P11.CFGCanonicalWindow
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Normalize any concatenation of admissible codes and pure
fillers. The physical word can be permuted without requiring a
unique decoding of its concatenation. -/

namespace P11.FixedTyping

variable {W : Type*} [Monoid W] {L : Set W} {a z : W}

def normalPart (a z : W) (d₀ : ℕ) (code : Bool) (v : ℕ) : W :=
  if code then a^(v-d₀)*z else a^v

theorem wordDist_mul {u v x y : W} (h₁ : WordDist L u v) (h₂ : WordDist L x y) :
    WordDist L (u*x) (v*y) := (h₁.append_right x).trans (h₂.append_left v)

theorem normalPart_mul {d d₀ v w : ℕ} {b c : Bool}
    (hcomm : WordDist L (z*a^d) (a^d*z)) (hdup : WordDist L (z*z) (a^d₀*z))
    (hd₀ : d ∣ d₀) (hw : d ∣ w)
    (hb : b=true → d₀≤v) (hc : c=true → d₀≤w) :
    WordDist L (normalPart a z d₀ b v * normalPart a z d₀ c w)
      (normalPart a z d₀ (b||c) (v+w)) := by
  cases b with
  | false =>
    cases c with
    | false => simp only [normalPart,Bool.false_eq_true,↓reduceIte,Bool.false_or,pow_add]
               exact WordDist.refl _
    | true =>
      have hc' := hc rfl
      have he : v+w-d₀=v+(w-d₀) := by omega
      simp only [normalPart,Bool.false_eq_true,↓reduceIte,Bool.false_or,he,pow_add,mul_assoc]
      exact WordDist.refl _
  | true =>
    have hb' := hb rfl
    cases c with
    | false =>
      have he : v+w-d₀=(v-d₀)+w := by omega
      have ht := (hcomm.power_commute_of_dvd hw).append_left (a^(v-d₀))
      simpa only [normalPart,Bool.false_eq_true,Bool.true_or,↓reduceIte,he,pow_add,mul_assoc] using ht
    | true =>
      have hc' := hc rfl
      have hh := hcomm.power_commute_of_dvd (Nat.dvd_sub hw hd₀)
      have ht := (hh.append_left (a^(v-d₀))).append_right z
      have hc₁ : WordDist L ((a^(v-d₀)*z)*(a^(w-d₀)*z))
          (a^((v-d₀)+(w-d₀))*(z*z)) := by
        simpa only [pow_add,mul_assoc] using ht
      have hc₂ := hdup.append_left (a^((v-d₀)+(w-d₀)))
      have hsum : (v-d₀)+(w-d₀)+d₀=v+w-d₀ := by omega
      exact hc₁.trans (by
        simpa only [normalPart,Bool.true_or,↓reduceIte,← mul_assoc (a^((v-d₀)+(w-d₀))),
          ← pow_add,hsum] using hc₂)

structure CodePiece (W : Type*) where
  word : W
  value : ℕ
  code : Bool

namespace CodePiece

def total (ps : List (CodePiece W)) : ℕ := (ps.map value).sum
def product (ps : List (CodePiece W)) : W := (ps.map word).prod
def hasCode (ps : List (CodePiece W)) : Bool := ps.any code

def Valid (L : Set W) (a z : W) (d d₀ : ℕ) (p : CodePiece W) : Prop :=
  d ∣ p.value ∧ (p.code=true → d₀≤p.value) ∧
    WordDist L p.word (normalPart a z d₀ p.code p.value)

theorem normalize {d d₀ : ℕ} (hcomm : WordDist L (z*a^d) (a^d*z))
    (hdup : WordDist L (z*z) (a^d₀*z)) (hd₀ : d ∣ d₀)
    (ps : List (CodePiece W)) (hp : ∀ p ∈ ps, p.Valid L a z d d₀) :
    (d ∣ total ps) ∧ (hasCode ps=true → d₀≤total ps) ∧
      WordDist L (product ps) (normalPart a z d₀ (hasCode ps) (total ps)) := by
  induction ps with
  | nil =>
    simp only [total,product,hasCode,List.map_nil,List.sum_nil,List.prod_nil,List.any_nil,
      normalPart,Bool.false_eq_true,↓reduceIte,pow_zero]
    exact ⟨dvd_zero _,(fun h => False.elim h),WordDist.refl _⟩
  | cons p ps ih =>
    obtain ⟨hd,hv,hl⟩ := hp p (by simp)
    obtain ⟨hd',hv',hr⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    simp only [total,product,hasCode,List.map_cons,List.sum_cons,List.prod_cons,List.any_cons]
    refine ⟨Nat.dvd_add hd hd',?_,?_⟩
    · intro h
      exact (Bool.or_eq_true_iff.mp h).elim (fun h => (hv h).trans (Nat.le_add_right ..))
        (fun h => (hv' h).trans (Nat.le_add_left ..))
    · exact (wordDist_mul hl hr).trans (normalPart_mul hcomm hdup hd₀ hd' hv hv')

/-- Every ordering of the given admissible pieces with the target
total value is accepted in the same exterior context. -/
theorem permutations_accepted {d d₀ V : ℕ} {l r : W}
    (hcomm : WordDist L (z*a^d) (a^d*z)) (hdup : WordDist L (z*z) (a^d₀*z)) (hd₀ : d ∣ d₀)
    {ps qs : List (CodePiece W)} (hp : ∀ p ∈ ps, p.Valid L a z d d₀)
    (hval : total ps=V) (hcode : hasCode ps=true) (hperm : qs.Perm ps)
    (hacc : l*(a^(V-d₀)*z)*r ∈ L) :
    l*(product qs)*r ∈ L := by
  have hval' : total qs=V := ((hperm.map value).sum_eq).trans hval
  have hcode' : hasCode qs=true := by
    obtain ⟨p,hp,he⟩ := List.any_eq_true.mp hcode
    exact List.any_eq_true.mpr ⟨p,hperm.mem_iff.mpr hp,he⟩
  have hnorm := (normalize hcomm hdup hd₀ qs (fun p hm => hp p (hperm.mem_iff.mp hm))).2.2
  rw [hval',hcode',normalPart,if_pos rfl] at hnorm
  exact (hnorm l r).mpr hacc

end CodePiece
end P11.FixedTyping
