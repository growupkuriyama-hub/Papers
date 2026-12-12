import P11.CFGTwoMaskReplay
import P11.TransientFibreCondition

/-! The group key of the local-period proof consists of the original
nonterminal, the original subtree type and the starting phase.
Shortestness fixes the width and periodicity fixes its two exterior
fragments. These claims concern literal words. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A M : Type*} [Monoid M] {G : BinaryCFG N A} {X Y : N}

def Parse.typedShortest (p : Parse G X) (s : FreeMonoid A →* M) : Prop :=
  ∀ q : Parse G X, s (ofList q.yield)=s (ofList p.yield) → p.yield.length≤q.yield.length

theorem ParseContext.typed_shortest_focus (c : ParseContext G Y X)
    (p : Parse G Y) (s : FreeMonoid A →* M) (h : (c.plug p).typedShortest s) :
    p.typedShortest s := by
  intro q hq
  have he : s (ofList (c.plug q).yield)=s (ofList (c.plug p).yield) := by
    simp only [c.plug_yield, ofList_append, map_mul, hq]
  have hlen := h (c.plug q) he
  simp only [c.plug_yield,List.length_append] at hlen
  omega

theorem BatchSite.width_eq_of_typed_key {p : Parse G X} (s : FreeMonoid A →* M)
    (h : p.typedShortest s) (a b : BatchSite p Y)
    (hk : s (ofList a.before.yield)=s (ofList b.before.yield)) :
    a.before.yield.length=b.before.yield.length := by
  have h₁ := a.context.typed_shortest_focus a.before s (by rwa [a.original])
  have h₂ := b.context.typed_shortest_focus b.before s (by rwa [b.original])
  exact le_antisymm (h₁ b.before hk.symm) (h₂ a.before hk)

end P11.FixedTyping.BinaryCFG

namespace P11.FixedTyping.LocalPeriod

variable {A : Type*}

def powerWord (a : List A) : ℕ → List A
  | 0 => []
  | n+1 => a ++ powerWord a n

theorem powerWord_length (a : List A) (n : ℕ) : (powerWord a n).length=n*a.length := by
  induction n with
  | zero => simp [powerWord]
  | succ n ih => simp [powerWord,ih,Nat.succ_mul,Nat.add_comm]

theorem powerWord_letter (a : List A) (n : ℕ) {i : ℕ} (hi : i<n*a.length) :
    (powerWord a n)[i]?=a[i%a.length]? := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [powerWord]
    by_cases hl : i < a.length
    · rw [List.getElem?_append_left hl,Nat.mod_eq_of_lt hl]
    · have hl' : a.length ≤ i := by omega
      have hi' : i-a.length<n*a.length := by rw [Nat.succ_mul] at hi; omega
      have hm : (i-a.length)%a.length=i%a.length := by
        conv_rhs => rw [← Nat.sub_add_cancel hl',Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
      rw [List.getElem?_append_right hl',ih hi',hm]

def slice (w : List A) (i k : ℕ) : List A := (w.drop i).take k

theorem slice_same_phase (a : List A) {copies i j len : ℕ}
    (hi : i+len≤copies*a.length) (hj : j+len≤copies*a.length)
    (hp : i%a.length=j%a.length) :
    slice (powerWord a copies) i len = slice (powerWord a copies) j len := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k<len
  · simp only [slice,List.getElem?_take_of_lt hk,List.getElem?_drop]
    rw [powerWord_letter a copies (by omega),powerWord_letter a copies (by omega)]
    rw [Nat.add_mod i k,Nat.add_mod j k,hp]
  · simp only [slice,List.getElem?_take_eq_none (show len≤k by omega)]

def padRight (period e : ℕ) : ℕ := (period-e%period)%period

private theorem mod_cleared (i b : ℕ) : (i-i%b)%b=0 := by
  have he := Nat.mod_add_div i b
  rw [show i-i%b=b*(i/b) by omega,Nat.mul_mod_right]

theorem padRight_same_phase {b i j n : ℕ} (hp : i%b=j%b) :
    padRight b (i+n)=padRight b (j+n) := by
  unfold padRight
  rw [Nat.add_mod i n,Nat.add_mod j n,hp]

/-- Rounded-to-block left and right fragments agree for two occurrences
with equal width and phase. Both are computed in the original power,
not parsed as stand-alone grammatical objects. -/
theorem equal_period_frames (a : List A) {copies i j width : ℕ}
    (hp : i%a.length=j%a.length)
    (hi : i+width+padRight a.length (i+width)≤copies*a.length)
    (hj : j+width+padRight a.length (j+width)≤copies*a.length) :
    slice (powerWord a copies) (i-i%a.length) (i%a.length) =
      slice (powerWord a copies) (j-j%a.length) (j%a.length) ∧
    slice (powerWord a copies) (i+width) (padRight a.length (i+width)) =
      slice (powerWord a copies) (j+width) (padRight a.length (j+width)) := by
  have hr := padRight_same_phase (n:=width) hp
  have hlmod : (i-i%a.length)%a.length=(j-j%a.length)%a.length := by
    rw [mod_cleared,mod_cleared]
  have hrmod : (i+width)%a.length=(j+width)%a.length := by
    rw [Nat.add_mod i width,Nat.add_mod j width,hp]
  have hi' := Nat.mod_le i a.length
  have hj' := Nat.mod_le j a.length
  constructor
  · calc
      _ = slice (powerWord a copies) (j-j%a.length) (i%a.length) :=
        slice_same_phase a (by omega) (by omega) hlmod
      _ = _ := by rw [hp]
  · calc
      _ = slice (powerWord a copies) (j+width) (padRight a.length (i+width)) :=
        slice_same_phase a hi (by omega) hrmod
      _ = _ := by rw [hr]


/-- Rounding a subtree outwards to copy boundaries stays inside its
lot when the lot endpoints themselves are copy boundaries. -/
theorem extend_in_aligned_lot {b lower upper start width : ℕ} (hb : 0<b)
    (hl : lower%b=0) (hu : upper%b=0)
    (h₁ : lower≤start) (h₂ : start+width≤upper) :
    lower≤start-start%b ∧ start+width+padRight b (start+width)≤upper := by
  have hs := Nat.mod_add_div start b
  have he := Nat.mod_add_div (start+width) b
  have hli := Nat.mod_add_div lower b
  have hui := Nat.mod_add_div upper b
  rw [hl,Nat.zero_add] at hli
  rw [hu,Nat.zero_add] at hui
  constructor
  · have hh := Nat.mul_le_mul_left b (Nat.div_le_div_right (c := b) h₁)
    omega
  · by_cases hzero : (start+width)%b=0
    · simpa [padRight,hzero] using h₂
    · have hrem : 0 < (start+width)%b := by omega
      have hlt := Nat.mod_lt (start+width) hb
      have hpad : padRight b (start+width)=b-(start+width)%b := by
        unfold padRight
        exact Nat.mod_eq_of_lt (by omega)
      have hdiv := Nat.div_le_div_right (c := b) h₂
      have hstrict : (start+width)/b < upper/b := by
        by_contra hh
        have hEq : (start+width)/b=upper/b := by omega
        rw [hEq] at he
        omega
      have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hstrict)
      rw [Nat.mul_succ] at hmul
      rw [hpad]
      omega

end P11.FixedTyping.LocalPeriod
