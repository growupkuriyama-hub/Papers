import P13.EnlargedData

/-! The bounded product domain in the revised fixed-cap learner.
Enumeration uses empty padding, so the upper bound needs no extra
geometric-sum factor. Lists may contain duplicate spellings. -/
namespace P13.CappedProductDomain

variable {A : Type}

def tuples (base : List (List A)) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => ([] :: base).flatMap fun b => (tuples base k).map (b ++ ·)

def AtMost (B : List A → Prop) (k : Nat) (w : List A) : Prop :=
  ∃ xs : List (List A), xs.length ≤ k ∧ (∀ x ∈ xs, B x) ∧ xs.flatten = w

theorem tuples_length (base : List (List A)) (k : Nat) :
    (tuples base k).length = (base.length+1)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tuples,List.length_flatMap]
    have aux (b : List (List A)) :
        ((b.map (fun x => ((tuples base k).map (x ++ ·)).length)).sum) =
          (tuples base k).length * b.length := by
      induction b with
      | nil => simp
      | cons x b ih' =>
        rw [List.map_cons, List.sum_cons, ih', List.length_map, List.length_cons, Nat.mul_succ, Nat.add_comm]
    rw [aux,ih,Nat.pow_succ]
    rfl

theorem mem_tuples (base : List (List A)) (k : Nat) (w : List A) :
    w ∈ tuples base k ↔ AtMost (· ∈ base) k w := by
  induction k generalizing w with
  | zero =>
    constructor
    · intro h
      obtain rfl : w = [] := by simpa [tuples] using h
      exact ⟨[],by simp,by simp,rfl⟩
    · rintro ⟨xs,hxs,_,rfl⟩
      have e : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hxs)
      simp [e,tuples]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      obtain ⟨xs,hxs,hB,rfl⟩ := (ih _).1 ht
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨xs,by omega,hB,rfl⟩
      · exact ⟨b::xs,by simpa using Nat.succ_le_succ hxs,
          fun x hx => (List.mem_cons.mp hx).elim (· ▸ hb) (hB x),rfl⟩
    · rintro ⟨xs,hxs,hB,rfl⟩
      apply List.mem_flatMap.mpr
      cases xs with
      | nil =>
        exact ⟨[],by simp,List.mem_map.mpr ⟨[],(ih []).2 ⟨[],by simp,by simp,rfl⟩,rfl⟩⟩
      | cons b xs =>
        refine ⟨b,List.mem_cons_of_mem _ (hB b (by simp)),List.mem_map.mpr ⟨_,(ih _).2 ?_,rfl⟩⟩
        exact ⟨xs,Nat.le_of_succ_le_succ hxs,
          fun x hx => hB x (List.mem_cons_of_mem _ hx),rfl⟩

def listAt (base : List (List A)) (k l : Nat) : List (List A) :=
  (tuples base k).filter fun w => decide (w.length ≤ l)

private theorem factor_length_le {xs : List (List A)} {x : List A} (hx : x ∈ xs) :
    x.length ≤ xs.flatten.length := by
  induction xs with
  | nil => simp at hx
  | cons b xs ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h
      omega

/-- Long factors cannot occur in a short concatenation. Thus it suffices to
provide the bounded base enumeration, not a list of the full regular basis. -/
theorem listAt_complete (base : List (List A)) (B : List A → Prop) (k l : Nat)
    (hBase : ∀ x, x ∈ base ↔ B x ∧ x.length ≤ l) (w : List A) :
    w ∈ listAt base k l ↔ AtMost B k w ∧ w.length ≤ l := by
  simp only [listAt,List.mem_filter,decide_eq_true_eq,mem_tuples]
  constructor
  · rintro ⟨⟨xs,hxs,h,re⟩,hl⟩
    exact ⟨⟨xs,hxs,fun x hx => ((hBase x).1 (h x hx)).1,re⟩,hl⟩
  · rintro ⟨⟨xs,hxs,h,rfl⟩,hl⟩
    exact ⟨⟨xs,hxs,fun x hx =>
      (hBase x).2 ⟨h x hx, Nat.le_trans (factor_length_le hx) hl⟩,rfl⟩,hl⟩

theorem listAt_bound (base : List (List A)) (k l : Nat) :
    (listAt base k l).length ≤ (base.length+1)^k := by
  rw [← tuples_length]
  exact List.length_filter_le _ _


/-- Even before the final length filter, a candidate never exceeds the
total length allowed by its number of factors. -/
theorem tuple_width (base : List (List A)) (l k : Nat)
    (hbase : ∀ x ∈ base, x.length ≤ l) {w : List A} (hw : w ∈ tuples base k) :
    w.length ≤ k*l := by
  obtain ⟨xs,hxs,hB,rfl⟩ := (mem_tuples base k w).1 hw
  have total (ys : List (List A)) (h : ∀ x ∈ ys, x.length ≤ l) :
      ys.flatten.length ≤ ys.length*l := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have hy := h y (List.mem_cons_self ..)
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega
  exact Nat.le_trans (total xs fun x hx => hbase x (hB x hx)) (Nat.mul_le_mul_right _ hxs)

variable [DecidableEq A]

/-- The fixed-domain preimage is computed by scanning only the enumerated
domain, not all words at lengths occurring in the sample. -/
def enlarge (base : List (List A)) (k l : Nat) (psi : List A → List A)
    (K : List (List A)) : List (List A) :=
  EnlargedData.image id (K ++ (listAt base k l).filter (fun v => decide (psi v ∈ K)))

theorem mem_enlarge (base : List (List A)) (B : List A → Prop) (k l : Nat)
    (hBase : ∀ x, x ∈ base ↔ B x ∧ x.length ≤ l) (psi : List A → List A)
    (hpsi : ∀ x, (psi x).length = x.length) (K : List (List A))
    (hK : ∀ x ∈ K, x.length ≤ l) (w : List A) :
    w ∈ enlarge base k l psi K ↔ w ∈ K ∨ (AtMost B k w ∧ psi w ∈ K) := by
  simp only [enlarge,EnlargedData.mem_image,id_eq,exists_eq_right,List.mem_append,
    List.mem_filter,decide_eq_true_eq,listAt_complete base B k l hBase]
  constructor
  · rintro (h | ⟨⟨h,_⟩,hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h,hm⟩
  · rintro (h | ⟨h,hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨h,by simpa only [hpsi w] using hK _ hm⟩,hm⟩

theorem enlarge_nodup (base : List (List A)) (k l : Nat) (psi : List A → List A)
    (K : List (List A)) : (enlarge base k l psi K).Nodup :=
  EnlargedData.nodup_image _ _

end P13.CappedProductDomain
