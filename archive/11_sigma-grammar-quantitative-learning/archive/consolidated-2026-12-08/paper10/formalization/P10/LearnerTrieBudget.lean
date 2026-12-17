import P10.LearnerWordKeys
import Mathlib.Tactic.Ring

namespace P10.Reconstruction

structure InternerBatch where
  last : KeyInterner
  ids : List Nat
  work : Nat

def KeyInterner.batch (s : KeyInterner) (w : Nat) : List (List Nat) → InternerBatch
  | [] => ⟨s,[],0⟩
  | q::qs =>
    let key := packWords w q
    let out := s.intern key
    let tail := out.1.batch w qs
    ⟨tail.last,out.2::tail.ids,1+key.length+s.internCost key+tail.work⟩

theorem KeyInterner.batch_preserves (s : KeyInterner) (w : Nat) (qs : List (List Nat))
    (k : List Bool) (j : Nat) (h : s.dictionary.find k = some j) :
    (s.batch w qs).last.dictionary.find k = some j := by
  induction qs generalizing s with
  | nil => exact h
  | cons q qs ih => exact ih _ ((s.intern_preserves (packWords w q) k j) h)

theorem KeyInterner.batch_valid (s : KeyInterner) (w : Nat) (qs : List (List Nat)) (hs : s.Valid) :
    (s.batch w qs).last.Valid := by
  induction qs generalizing s with
  | nil => exact hs
  | cons q qs ih => exact ih _ (s.intern_valid (packWords w q) hs)

theorem KeyInterner.batch_next (s : KeyInterner) (w : Nat) (qs : List (List Nat)) :
    (s.batch w qs).last.next ≤ s.next+qs.length := by
  induction qs generalizing s with
  | nil => simp [KeyInterner.batch]
  | cons q qs ih =>
    have h := ih (s.intern (packWords w q)).1
    have h' := s.intern_next_le (packWords w q)
    simp only [KeyInterner.batch,List.length_cons]
    omega

theorem KeyInterner.batch_exact (s : KeyInterner) (w : Nat) (qs : List (List Nat)) :
    List.Forall₂
      (fun q j => (s.batch w qs).last.dictionary.find (packWords w q) = some j)
      qs (s.batch w qs).ids := by
  induction qs generalizing s with
  | nil => exact .nil
  | cons q qs ih =>
    apply List.Forall₂.cons
    · exact ((s.intern (packWords w q)).1).batch_preserves w qs _ _ (s.intern_find (packWords w q))
    · exact ih _

theorem KeyInterner.batch_id_eq_iff (s : KeyInterner) (w : Nat) (qs : List (List Nat))
    (hs : s.Valid) {q q' : List Nat} {i j : Nat}
    (hi : (s.batch w qs).last.dictionary.find (packWords w q) = some i)
    (hj : (s.batch w qs).last.dictionary.find (packWords w q') = some j)
    (hw : 0<w) (hq : ∀ x∈q, x<2^w) (hq' : ∀ x∈q', x<2^w) :
    i=j ↔ q=q' := by
  constructor
  · rintro rfl
    exact packWords_inj hw hq hq' ((s.batch_valid w qs hs).2 _ _ _ hi hj)
  · rintro rfl
    exact Option.some.inj (hi.symm.trans hj)

theorem KeyInterner.batch_work_le (s : KeyInterner) (w : Nat) (qs : List (List Nat)) (d : Nat)
    (h : ∀ q ∈ qs, q.length ≤ d) :
    (s.batch w qs).work ≤ 3 * qs.length * (d*w+1) := by
  induction qs generalizing s with
  | nil => simp [KeyInterner.batch]
  | cons q qs ih =>
    have ht := ih (s.intern (packWords w q)).1 (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hq := Nat.mul_le_mul_right w (h q List.mem_cons_self)
    have hC := s.internCost_le (packWords w q)
    simp only [KeyInterner.batch,packWords_length,List.length_cons] at hC ⊢
    calc
      _ ≤ 3*(d*w+1) + 3*qs.length*(d*w+1) := by omega
      _ = _ := by ring

/-- An annotation of the indexed implementation's word-RAM charges.
The key streams count: subtree interning, context interning, and the
(context, observer value) bucket dictionary. Key preparation, table
evaluation, output rules, and input-array passes use a linear allowance. -/
def learnerWordBudget (n r w : Nat) (subtree context buckets : List (List Nat)) : Nat :=
  (KeyInterner.initial.batch w subtree).work +
  (KeyInterner.initial.batch w context).work +
  (KeyInterner.initial.batch w buckets).work +
  3*n*(2*n.log2+8) + 20*(r+1)*n

theorem learnerWordBudget_le (n r H : Nat) (subtree context buckets : List (List Nat))
    (hn : n ≤ H) (hs : subtree.length ≤ n) (hc : context.length ≤ n) (hb : buckets.length ≤ n)
    (hS : ∀ q∈subtree, q.length ≤ r+1)
    (hC : ∀ q∈context, q.length ≤ r+3)
    (hB : ∀ q∈buckets, q.length ≤ 2) :
    learnerWordBudget n r (keyWordWidth H) subtree context buckets ≤
      100*(r+1)*n*keyWordWidth H := by
  let w := keyWordWidth H
  have hw : 1 ≤ w := by simp [w,keyWordWidth]
  have hlog : n.log2 ≤ w := by
    by_cases h0 : n=0
    · simp [h0]
    · exact ((Nat.log2_lt h0).mpr (fits_keyWordWidth hn)).le
  have h₁ := KeyInterner.initial.batch_work_le w subtree (r+1) hS
  have h₂ := KeyInterner.initial.batch_work_le w context (r+3) hC
  have h₃ := KeyInterner.initial.batch_work_le w buckets 2 hB
  have w₁ : (r+1)*w+1 ≤ (r+2)*w := by
    calc
      _ ≤ (r+1)*w+w := Nat.add_le_add_left hw _
      _ = _ := by ring
  have w₂ : (r+3)*w+1 ≤ (r+4)*w := by
    calc
      _ ≤ (r+3)*w+w := Nat.add_le_add_left hw _
      _ = _ := by ring
  have w₃ : 2*w+1 ≤ 3*w := by omega
  have l₁ := h₁.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs) w₁)
  have l₂ := h₂.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hc) w₂)
  have l₃ := h₃.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hb) w₃)
  have lg : 2*n.log2+8 ≤ 10*w := by omega
  have lf := Nat.mul_le_mul_left (3*n) lg
  have ln := Nat.mul_le_mul_left (20*(r+1)*n) hw
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l₁ l₂) l₃) lf) ln
  unfold learnerWordBudget
  have hsum' := hsum
  simp only [Nat.mul_one] at hsum'
  refine hsum'.trans ?_
  calc
    _ = (26*r+77)*n*w := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right w (Nat.mul_le_mul_right n _)
      omega

end P10.Reconstruction
