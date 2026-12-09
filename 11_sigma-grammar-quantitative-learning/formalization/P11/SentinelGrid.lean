import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Occupied grid levels in the many-sentinel argument.
Count only cells having an actual selected position; bad levels
give a factor-of-two loss, independently of where the bad levels occur. -/

namespace P11.FixedTyping.Grid

def cells (B : ℕ) (starts : Finset ℕ) (i : ℕ) : Finset ℕ :=
  starts.image (fun x => x / B^i)

def children (B : ℕ) (starts : Finset ℕ) (i p : ℕ) : Finset ℕ :=
  (cells B starts i).filter (fun x => x/B=p)

def Good (B h : ℕ) (starts : Finset ℕ) (i : ℕ) : Prop :=
  ∃ p ∈ cells B starts (i+1), 2*h+3 ≤ (children B starts i p).card

instance (B h : ℕ) (starts : Finset ℕ) (i : ℕ) : Decidable (Good B h starts i) := by
  unfold Good
  infer_instance

def badCount (B h : ℕ) (starts : Finset ℕ) (J : ℕ) : ℕ :=
  ((Finset.range J).filter (fun i => ¬ Good B h starts i)).card

theorem cells_succ (B : ℕ) (s : Finset ℕ) (i : ℕ) :
    cells B s (i+1) = (cells B s i).image (fun x => x/B) := by
  simp only [cells,Finset.image_image,Function.comp_def,Nat.div_div_eq_div_mul,pow_succ]

theorem div_block_bounds {B p q : ℕ} (hB : 0<B) (h : q/B=p) :
    B*p≤q ∧ q<B*p+B := by
  have hmod := Nat.mod_lt q hB
  have he := Nat.mod_add_div q B
  rw [h] at he
  omega

theorem children_bound {B : ℕ} (hB : 0<B) (s : Finset ℕ) (i p : ℕ) :
    (children B s i p).card ≤ B := by
  have hm : children B s i p ⊆ Finset.Ico (B*p) (B*p+B) := by
    intro x hx
    exact Finset.mem_Ico.mpr (div_block_bounds hB (Finset.mem_filter.mp hx).2)
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using Finset.card_le_card hm

private theorem count_step {B c : ℕ} (s : Finset ℕ) (i : ℕ)
    (h : ∀ p ∈ cells B s (i+1), (children B s i p).card ≤ c) :
    (cells B s i).card ≤ (cells B s (i+1)).card*c := by
  have hsum : (cells B s i).card =
      ∑ p ∈ cells B s (i+1), (children B s i p).card := by
    apply Finset.card_eq_sum_card_fiberwise (f := fun x => x/B)
    intro x hx
    rw [cells_succ]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  rw [hsum]
  simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Finset.sum_le_sum h

theorem badCount_succ (B h : ℕ) (s : Finset ℕ) (J : ℕ) :
    badCount B h s (J+1) = badCount B h s J + (if Good B h s J then 0 else 1) := by
  classical
  by_cases hg : Good B h s J
  · simp [badCount,Finset.range_succ,Finset.filter_insert,hg]
  · have hm : J ∉ (Finset.range J).filter (fun i => ¬ Good B h s i) := by simp
    simp [badCount,Finset.range_succ,Finset.filter_insert,hg,hm]

/-- Integer form of the loss by bad levels. It avoids real logarithms
and handles empty occupied levels without division. -/
theorem count_bad_levels (h : ℕ) (s : Finset ℕ) (J : ℕ) :
    let B := 4*(h+2)
    s.card*2^(badCount B h s J) ≤ (cells B s J).card*B^J := by
  classical
  let B := 4*(h+2)
  let C := 2*(h+2)
  have hB : 0<B := by dsimp [B]; omega
  have hBC : 2*C=B := by dsimp [B,C]; omega
  change s.card*2^(badCount B h s J) ≤ (cells B s J).card*B^J
  induction J with
  | zero => simp [badCount,cells]
  | succ J ih =>
    rw [badCount_succ,pow_succ B]
    by_cases hgood : Good B h s J
    · simp only [hgood,if_true,Nat.add_zero]
      have hl := count_step s J (fun p _ => children_bound hB s J p)
      have he := Nat.mul_le_mul_right (B^J) hl
      apply ih.trans
      calc
        _ ≤ ((cells B s (J+1)).card*B)*B^J := he
        _ = _ := by ac_rfl
    · simp only [hgood,if_false,pow_succ 2]
      have hl : (cells B s J).card ≤ (cells B s (J+1)).card*C := by
        apply count_step
        intro p hp
        have hn : ¬ 2*h+3 ≤ (children B s J p).card := fun hk => hgood ⟨p,hp,hk⟩
        dsimp [C]
        omega
      have he := Nat.mul_le_mul_right 2 (ih.trans (Nat.mul_le_mul_right (B^J) hl))
      calc
        _ ≤ ((cells B s (J+1)).card*C*B^J)*2 := by
          simpa only [Nat.mul_assoc] using he
        _ = _ := by rw [← hBC]; ac_rfl

theorem top_count_le_one {B J : ℕ} (s : Finset ℕ) (ht : ∀ x ∈ s, x<B^J) :
    (cells B s J).card≤1 := by
  have h : cells B s J ⊆ {0} := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_singleton.mpr (Nat.div_eq_of_lt (ht x hx))
  simpa using Finset.card_le_card h

/-- With a minimal covering scale, and a density mP≥n,
the loss from all bad levels is no more than BP. -/
theorem dense_bad_level_bound (h : ℕ) (s : Finset ℕ) (J n P : ℕ)
    (hs : 0<s.card) (hd : n≤s.card*P) :
    let B := 4*(h+2)
    (∀ x ∈ s, x<B^J) → B^J≤B*n → 2^(badCount B h s J)≤B*P := by
  dsimp only
  let B := 4*(h+2)
  intro ht hn
  have h₁ := count_bad_levels h s J
  have h₂ := Nat.mul_le_mul_right (B^J) (top_count_le_one s ht)
  have hh := h₁.trans (by simpa only [Nat.one_mul] using h₂)
  have h₃ := (hh.trans hn).trans (Nat.mul_le_mul_left B hd)
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_left_comm] using h₃) hs

/-- From at least 2h+3 occupied children of one parent, one parity
class contains h+2 vertices. Distinct vertices of the same parity
are separated by at least one unchosen child. -/
theorem spaced_children {B h i p : ℕ} {s : Finset ℕ}
    (hcard : 2*h+3 ≤ (children B s i p).card) :
    ∃ t ⊆ children B s i p, t.card=h+2 ∧
      ∃ bit, ∀ x ∈ t, x%2=bit := by
  classical
  let c := children B s i p
  let even := c.filter (fun x => x%2=0)
  let odd := c.filter (fun x => x%2≠0)
  have he : even.card+odd.card=c.card := Finset.filter_card_add_filter_neg_card_eq_card _
  by_cases hbig : h+2≤even.card
  · obtain ⟨t,ht,hn⟩ := Finset.exists_subset_card_eq hbig
    exact ⟨t,ht.trans (Finset.filter_subset _ _),hn,0,
      fun x hx => (Finset.mem_filter.mp (ht hx)).2⟩
  · have hbig' : h+2≤odd.card := by change 2*h+3≤c.card at hcard; omega
    obtain ⟨t,ht,hn⟩ := Finset.exists_subset_card_eq hbig'
    refine ⟨t,ht.trans (Finset.filter_subset _ _),hn,1,?_⟩
    intro x hx
    have hm := (Finset.mem_filter.mp (ht hx)).2
    have hl := Nat.mod_lt x (by decide : 0<2)
    omega

/-- Pull spaced child indices back to actual starts, not merely
to grid representatives. Every positive distance lies between the
child width (inclusive) and the parent width (exclusive). -/
theorem good_separated_starts {B h i : ℕ} (hB : 0<B) {s : Finset ℕ}
    (hg : Good B h s i) :
    ∃ t ⊆ s, t.card=h+2 ∧
      ∀ u ∈ t, ∀ v ∈ t, u<v → B^i≤v-u ∧ v-u<B^(i+1) := by
  classical
  obtain ⟨p,_,hc⟩ := hg
  obtain ⟨kids,hk,hcard,bit,hbit⟩ := spaced_children hc
  have hrep (x : {x // x ∈ kids}) : ∃ y ∈ s, y/B^i=x.val :=
    Finset.mem_image.mp (Finset.mem_filter.mp (hk x.property)).1
  let rep (x : {x // x ∈ kids}) := Classical.choose (hrep x)
  have hr (x : {x // x ∈ kids}) : rep x ∈ s ∧ rep x/B^i=x.val :=
    Classical.choose_spec (hrep x)
  have hi : Function.Injective rep := by
    intro x y h
    apply Subtype.ext
    rw [← (hr x).2, ← (hr y).2,h]
  let out := kids.attach.image rep
  have hcount : out.card=h+2 := by
    rw [Finset.card_image_of_injective _ hi,Finset.card_attach,hcard]
  refine ⟨out,?_,hcount,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hr x).1
  · intro u hu v hv huv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hv
    have hxy : x.val < y.val := by
      have hle : x.val≤y.val := by
        rw [← (hr x).2,← (hr y).2]
        exact Nat.div_le_div_right huv.le
      refine lt_of_le_of_ne hle (fun h => ?_)
      exact (Nat.ne_of_lt huv) (congrArg rep (Subtype.ext h))
    have hsep : x.val+2≤y.val := by
      have hx := hbit x x.property
      have hy := hbit y y.property
      omega
    have hpx := div_block_bounds (Nat.pow_pos (n:=i) hB) (hr x).2
    have hpy := div_block_bounds (Nat.pow_pos (n:=i) hB) (hr y).2
    have hprod := Nat.mul_le_mul_left (B^i) hsep
    rw [Nat.mul_add, Nat.mul_comm (B^i) 2] at hprod
    have parent (z : {x // x ∈ kids}) : rep z/B^(i+1)=p := by
      rw [pow_succ,← Nat.div_div_eq_div_mul,(hr z).2]
      exact (Finset.mem_filter.mp (hk z.property)).2
    have hx' := div_block_bounds (Nat.pow_pos (n:=i+1) hB) (parent x)
    have hy' := div_block_bounds (Nat.pow_pos (n:=i+1) hB) (parent y)
    exact ⟨by omega,by omega⟩

end P11.FixedTyping.Grid
