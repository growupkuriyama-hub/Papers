import P13.MCFGRunGather

/-! Clip an arbitrary contiguous stretch of a repeated positive
block into two short boundary fragments and aligned full copies.
The copy indices refer to the original run, not to the word after
subtree replacements. -/
namespace P13.MCFG.Record

open P11.FixedTyping
open P11.FixedTyping.LowerCodeWords (len_pow)

variable {A : Type*}

private theorem block_step (a : PosWord A) (n : ℕ) :
    (a.val^(n+1)).toList=a.val.toList++(a.val^n).toList := by
  rw [pow_succ',FreeMonoid.toList_mul]

private theorem positive_length (a : PosWord A) : 0<a.val.toList.length :=
  Nat.pos_of_ne_zero fun h => a.property (FreeMonoid.length_eq_zero.mp h)

private theorem power_prefix (a : PosWord A) (n k : ℕ) :
    ∃ (m : ℕ) (tail : List A), ((a.val^n).toList.take k)=(a.val^m).toList++tail ∧
      tail.length<a.val.toList.length := by
  induction n generalizing k with
  | zero =>
    refine ⟨0,[],?_,positive_length a⟩
    simp
  | succ n ih =>
    rw [block_step]
    by_cases h : k<a.val.toList.length
    · refine ⟨0,a.val.toList.take k,?_,(List.length_take_le ..).trans_lt h⟩
      rw [List.take_append_of_le_length h.le]
      simp
    · obtain ⟨m,tail,hs,ht⟩ := ih (k-a.val.toList.length)
      refine ⟨m+1,tail,?_,ht⟩
      have he : k=a.val.toList.length+(k-a.val.toList.length) := by omega
      conv_lhs => rw [he,List.take_append,hs]
      rw [block_step,List.append_assoc]

structure Clip (a : PosWord A) (n i k : ℕ) where
  left : List A
  copies : ℕ
  right : List A
  spells : ((a.val^n).toList.drop i).take k=left++(a.val^copies).toList++right
  left_short : left.length<a.val.toList.length
  right_short : right.length<a.val.toList.length
  aligned : 0<copies → ∃ first : ℕ, i+left.length=a.val.toList.length*first

theorem clip_exists (a : PosWord A) (n i k : ℕ) : Nonempty (Clip a n i k) := by
  induction n generalizing i k with
  | zero =>
    refine ⟨⟨[],0,[],?_,positive_length a,positive_length a,by omega⟩⟩
    simp
  | succ n ih =>
    by_cases h : a.val.toList.length ≤ i
    · obtain ⟨p⟩ := ih (i-a.val.toList.length) k
      refine ⟨⟨p.left,p.copies,p.right,?_,p.left_short,p.right_short,?_⟩⟩
      · have he : i=a.val.toList.length+(i-a.val.toList.length) := by omega
        rw [block_step]
        conv_lhs => rw [he,List.drop_append]
        exact p.spells
      · intro hn
        obtain ⟨j,hj⟩ := p.aligned hn
        refine ⟨j+1,?_⟩
        rw [Nat.mul_succ,←hj]
        omega
    · by_cases hi : i=0
      · subst i
        obtain ⟨m,r,hs,hr⟩ := power_prefix a (n+1) k
        exact ⟨⟨[],m,r,hs,positive_length a,hr,
          fun _ => ⟨0,by simp⟩⟩⟩
      · let left := a.val.toList.drop i
        have hLeft : left.length<a.val.toList.length := by
          dsimp only [left]; rw [List.length_drop]; omega
        have hOffset : i+left.length=a.val.toList.length := by
          dsimp only [left]; rw [List.length_drop]; omega
        have hDrop : (a.val^(n+1)).toList.drop i=left++(a.val^n).toList := by
          rw [block_step,List.drop_append_of_le_length (by omega)]
        by_cases hk : k≤left.length
        · refine ⟨⟨left.take k,0,[],?_,(List.length_take_le' ..).trans_lt hLeft,
              positive_length a,by omega⟩⟩
          rw [hDrop,List.take_append_of_le_length hk]
          simp
        · obtain ⟨m,r,hs,hr⟩ := power_prefix a n (k-left.length)
          refine ⟨⟨left,m,r,?_,hLeft,hr,fun _ => ⟨1,by rw [Nat.mul_one,hOffset]⟩⟩⟩
          have he : k=left.length+(k-left.length) := by omega
          rw [hDrop,he,List.take_append,hs,List.append_assoc]

theorem Clip.within {a : PosWord A} {n i k : ℕ} (c : Clip a n i k)
    (hin : i+k≤a.val.toList.length*n) (hp : 0<c.copies) :
    ∃ first : ℕ, i+c.left.length=a.val.toList.length*first ∧ first+c.copies≤n := by
  obtain ⟨j,hj⟩ := c.aligned hp
  have hl : (a.val^n).toList.length=a.val.toList.length*n := len_pow _ _
  have hk : k≤((a.val^n).toList.drop i).length := by
    rw [List.length_drop,hl]
    omega
  have hlen := congrArg List.length c.spells
  rw [List.length_take_of_le hk,List.length_append,List.length_append] at hlen
  have he : (a.val^c.copies).toList.length=a.val.toList.length*c.copies := len_pow _ _
  rw [he] at hlen
  refine ⟨j,hj,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (positive_length a)
  rw [Nat.mul_add,←hj]
  omega

def Clip.kept {a : PosWord A} {n i k : ℕ} (c : Clip a n i k) : List A :=
  c.left++(if c.copies=0 then [] else a.val.toList)++c.right

def Clip.moved {a : PosWord A} {n i k : ℕ} (c : Clip a n i k) : ℕ := c.copies-1

theorem Clip.kept_length {a : PosWord A} {n i k : ℕ} (c : Clip a n i k) :
    c.kept.length ≤ 3*a.val.toList.length := by
  have hl := c.left_short
  have hr := c.right_short
  unfold kept
  simp only [List.length_append]
  by_cases h : c.copies=0 <;> simp only [h,if_true,if_false,List.length_nil] <;> omega

theorem Clip.kept_nonempty {a : PosWord A} {n i k : ℕ} (c : Clip a n i k)
    (h : ((a.val^n).toList.drop i).take k ≠ []) : c.kept≠[] := by
  by_cases hz : c.copies=0
  · rw [c.spells,hz,pow_zero] at h
    simpa only [kept,hz,if_true,FreeMonoid.toList_one] using h
  · intro he
    have hh := congrArg List.length he
    have hp := positive_length a
    simp only [kept,hz,if_false,List.length_append,List.length_nil] at hh
    omega

end P13.MCFG.Record
