import P11.SentinelCodeProduct

/-! The greedy filler is a literal concatenation of supplied codes
followed by one pure block. A code's numerical value is kept
separate from the physical length of its word. -/

namespace P11.FixedTyping

namespace CodePiece

variable {W : Type*}

theorem total_append (ps qs : List (CodePiece W)) :
    total (ps++qs) = total ps+total qs := by
  simp only [total,List.map_append,List.sum_append]

theorem total_replicate (p : CodePiece W) (n : ℕ) : total (List.replicate n p) = n*p.value := by
  simp only [total,List.map_replicate,List.sum_replicate,Nat.nsmul_eq_mul]

/-- An upper ratio bound between successive denominations.
The input is in the order in which greedy division is performed. -/
def Ratios (Q : ℕ) : List (CodePiece W) → Prop
  | p::q::xs => p.value ≤ Q*q.value ∧ Ratios Q (q::xs)
  | _ => True

def TopBound (Q R : ℕ) : List (CodePiece W) → Prop
  | [] => True
  | p::_ => R≤Q*p.value

def greedy (xs : List (CodePiece W)) (R : ℕ) : List (CodePiece W) × ℕ :=
  match xs with
  | [] => ([],R)
  | p::ps =>
    let tail := greedy ps (R%p.value)
    (List.replicate (R/p.value) p ++ tail.1,tail.2)

structure GreedySpec (xs : List (CodePiece W)) (Q R d : ℕ) where
  total_exact : total (greedy xs R).1 + (greedy xs R).2 = R
  members : ∀ p ∈ (greedy xs R).1, p ∈ xs
  count : (greedy xs R).1.length ≤ xs.length*Q
  remainder_divisible : d ∣ (greedy xs R).2
  remainder_below_last : ∀ p, xs.getLast?=some p → (greedy xs R).2 < p.value

/-- The main greedy integer proof. After each division the
remainder is smaller than that denomination, so a bound on
adjacent ratios controls all subsequent quotients. -/
theorem greedy_spec (xs : List (CodePiece W)) {Q R d : ℕ}
    (hrat : Ratios Q xs) (htop : TopBound Q R xs) (hd : d ∣ R)
    (hpos : ∀ p ∈ xs, 0<p.value) (hdiv : ∀ p ∈ xs, d ∣ p.value) :
    GreedySpec xs Q R d := by
  induction xs generalizing R with
  | nil => exact ⟨by simp [greedy,total],by simp [greedy],by simp [greedy],hd,by simp⟩
  | cons p ps ih =>
    have hp := hpos p (by simp)
    have hpD := hdiv p (by simp)
    have hmod := Nat.mod_lt R hp
    have he := Nat.mod_add_div R p.value
    have hd' : d ∣ R%p.value := by
      have hh : p.value*(R/p.value)≤R := by omega
      have hD : d ∣ R-p.value*(R/p.value) := Nat.dvd_sub hd (dvd_mul_of_dvd_left hpD _)
      rwa [show R-p.value*(R/p.value) = R%p.value by omega] at hD
    have htail : Ratios Q ps := by
      cases ps with
      | nil => trivial
      | cons q qs => exact hrat.2
    have htop' : TopBound Q (R%p.value) ps := by
      cases ps with
      | nil => trivial
      | cons q qs => exact hmod.le.trans hrat.1
    have hq : R/p.value≤Q := by
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm p.value Q]
      exact htop
    let h := ih htail htop' hd' (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      (fun q hq => hdiv q (List.mem_cons_of_mem _ hq))
    refine ⟨?_,?_,?_,h.remainder_divisible,?_⟩
    · simp only [greedy,total_append,total_replicate]
      have hf := h.total_exact
      rw [Nat.add_assoc,hf,Nat.mul_comm (R/p.value),Nat.add_comm]
      exact he
    · intro q hq
      rcases List.mem_append.mp hq with hl | hl
      · exact List.mem_cons.mpr (Or.inl (List.eq_of_mem_replicate hl))
      · exact List.mem_cons_of_mem _ (h.members q hl)
    · simp only [greedy,List.length_append,List.length_replicate,List.length_cons,Nat.add_mul,
        Nat.one_mul]
      have ht := h.count
      omega
    · intro q hq'
      change (greedy ps (R%p.value)).2<q.value
      cases ps with
      | nil =>
        have heq : p=q := Option.some.inj hq'
        simpa only [greedy,← heq] using hmod
      | cons t ts => exact h.remainder_below_last q hq'

end CodePiece

open FreeMonoid

variable {A : Type*}

namespace CodePiece

theorem product_length_le {ps : List (CodePiece (FreeMonoid A))} {L₀ : ℕ}
    (h : ∀ p ∈ ps, p.word.length≤L₀) : (product ps).length≤ps.length*L₀ := by
  induction ps with
  | nil => simp [product]
  | cons p ps ih =>
    have hp := h p (by simp)
    have htail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [product,List.map_cons,List.prod_cons,FreeMonoid.length_mul,List.length_cons,
      Nat.add_mul,Nat.one_mul]
    exact (Nat.add_le_add hp htail).trans_eq (Nat.add_comm ..)

private theorem word_length_pow (a : FreeMonoid A) (n : ℕ) : (a^n).length=a.length*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,FreeMonoid.length_mul,ih,Nat.mul_succ]

/-- Append a pure block of exactly the remaining value. The
physical cost bound counts literal code lengths and the final pure
block, not the potentially much larger virtual values. -/
theorem exists_greedy_filler {L : Set (FreeMonoid A)} {a z : FreeMonoid A} {Q R d d₀ L₀ b : ℕ}
    (xs : List (CodePiece (FreeMonoid A))) (hrat : Ratios Q xs) (htop : TopBound Q R xs)
    (hd : d ∣ R) (hpos : ∀ p ∈ xs, 0<p.value)
    (hok : ∀ p ∈ xs, p.Valid L a z d d₀) (hL : ∀ p ∈ xs, p.word.length≤L₀)
    (hlast : xs.getLast?.map value = some b) :
    ∃ filler : List (CodePiece (FreeMonoid A)), total filler=R ∧
      (∀ p ∈ filler, p.Valid L a z d d₀) ∧
      (product filler).length≤xs.length*Q*L₀+a.length*b := by
  let h := greedy_spec xs hrat htop hd hpos (fun p hp => (hok p hp).1)
  let rem := (greedy xs R).2
  let tail : CodePiece (FreeMonoid A) := ⟨a^rem,rem,false⟩
  have hb : rem<b := by
    cases h : xs.getLast? with
    | none => simp [h] at hlast
    | some p =>
      have heq : p.value=b := Option.some.inj (by simpa only [h,Option.map_some] using hlast)
      rw [← heq]
      exact (greedy_spec xs hrat htop hd hpos (fun p hp => (hok p hp).1)).remainder_below_last p h
  refine ⟨(greedy xs R).1++[tail],?_,?_,?_⟩
  · rw [total_append]
    simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,tail,rem] using h.total_exact
  · intro p hp
    rcases List.mem_append.mp hp with ht | ht
    · exact hok p (h.members p ht)
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨h.remainder_divisible,(fun h => by cases h),WordDist.refl _⟩
  · have hh := product_length_le (fun p hp => hL p (h.members p hp))
    have hf := Nat.mul_le_mul_right L₀ h.count
    have htail := Nat.mul_le_mul_left a.length hb.le
    simp only [product,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,FreeMonoid.length_mul,tail,word_length_pow]
    exact Nat.add_le_add (hh.trans hf) htail

end CodePiece
end P11.FixedTyping
