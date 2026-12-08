import P10.BooleanAffine

namespace P10

def boolWrite {n : Nat} (v : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j=i then b else v j

theorem boolWrite_self {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    boolWrite v i (v i) = v := by
  funext j
  by_cases h : j=i
  · subst j; simp [boolWrite]
  · simp [boolWrite,h]

theorem boolWrite_cons_zero {n : Nat} (v : Fin n → Bool) (x b : Bool) :
    boolWrite (Fin.cons x v) 0 b = Fin.cons b v := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [boolWrite]
  · simp [boolWrite]

theorem boolWrite_cons_succ {n : Nat} (v : Fin n → Bool) (x b : Bool) (i : Fin n) :
    boolWrite (Fin.cons x v) i.succ b = Fin.cons x (boolWrite v i b) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [boolWrite,Ne.symm (Fin.succ_ne_zero i)]
  · simp [boolWrite]

theorem bool_coordinate_constant {n : Nat} (F : (Fin n → Bool) → Bool)
    (hinv : ∀ v i, F (boolWrite v i false) = F (boolWrite v i true))
    (u v : Fin n → Bool) : F u = F v := by
  have hreplace (w : Fin n → Bool) (i : Fin n) (b : Bool) :
      F (boolWrite w i b) = F w := by
    conv_rhs => rw [← boolWrite_self w i]
    cases b <;> cases e : w i <;> simp only [e,hinv]
  let mix (k : Nat) (i : Fin n) := if i.val < k then v i else u i
  have hmix : ∀ k ≤ n, F (mix k) = F u := by
    intro k
    induction k with
    | zero => intro _; simp [mix]
    | succ k ih =>
      intro hk
      let j : Fin n := ⟨k,by omega⟩
      have he : mix (k+1) = boolWrite (mix k) j (v j) := by
        funext i
        by_cases hi : i=j
        · subst i; simp [mix,boolWrite,j]
        · have hne : i.val ≠ k := fun he => hi (Fin.ext he)
          have he' : i.val < k+1 ↔ i.val < k := by omega
          simp [mix,boolWrite,hi,he']
      rw [he,hreplace]
      exact ih (by omega)
  have he : mix n = v := by funext i; simp [mix,i.isLt]
  exact (he ▸ hmix n (Nat.le_refl _)).symm

def BoolSquare {n : Nat} (f : (Fin n → Bool) → Bool) (i j : Fin n) (v : Fin n → Bool) : Prop :=
  (((f (boolWrite (boolWrite v i false) j false) ^^ f (boolWrite (boolWrite v i false) j true))
    ^^ f (boolWrite (boolWrite v i true) j false)) ^^ f (boolWrite (boolWrite v i true) j true)) = false

def BoolLinValue : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | _+1, m, v => (m 0 && v 0) ^^ BoolLinValue (Fin.tail m) (Fin.tail v)

def BoolVectorAffine {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ b m, ∀ v, f v = (b ^^ BoolLinValue m v)

private theorem xor_square_cross (a b c d : Bool) :
    (((a ^^ b) ^^ c) ^^ d) = false → (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_from_delta (a b c d e : Bool) :
    a = (b ^^ c) → (a ^^ d) = e → d = (b ^^ (e ^^ c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem bool_affine_of_vanishing_squares :
    ∀ {n : Nat} (f : (Fin n → Bool) → Bool),
      (∀ i j, i≠j → ∀ v, BoolSquare f i j v) → BoolVectorAffine f := by
  intro n
  induction n with
  | zero =>
    intro f _
    let u : Fin 0 → Bool := fun _ => false
    refine ⟨f u,u,?_⟩
    intro v
    have he : v = u := by funext i; exact Fin.elim0 i
    subst v
    simp [BoolLinValue]
  | succ n ih =>
    intro f h
    let f0 (v : Fin n → Bool) := f (Fin.cons false v)
    let δ (v : Fin n → Bool) := f (Fin.cons false v) ^^ f (Fin.cons true v)
    have hs0 : ∀ i j : Fin n, i≠j → ∀ v, BoolSquare f0 i j v := by
      intro i j hij v
      have hh := h i.succ j.succ (fun he => hij (Fin.succ_inj.mp he)) (Fin.cons false v)
      simpa [BoolSquare,boolWrite_cons_succ,f0] using hh
    obtain ⟨b,m,hbm⟩ := ih f0 hs0
    have hδ (v : Fin n → Bool) (i : Fin n) :
        δ (boolWrite v i false) = δ (boolWrite v i true) := by
      have hh := h 0 i.succ (Ne.symm (Fin.succ_ne_zero i)) (Fin.cons false v)
      simp only [BoolSquare,boolWrite_cons_zero,boolWrite_cons_succ] at hh
      exact xor_square_cross _ _ _ _ hh
    let d := δ (fun _ => false)
    have hconst (v : Fin n → Bool) : δ v = d :=
      bool_coordinate_constant δ hδ v _
    refine ⟨b,Fin.cons d m,?_⟩
    intro v
    rw [← Fin.cons_self_tail v]
    generalize he : v 0 = u
    generalize ht : Fin.tail v = t
    cases u
    · simpa [BoolLinValue,f0] using hbm t
    · have he := xor_from_delta (f0 t) b (BoolLinValue m t)
        (f (Fin.cons true t)) d (hbm t) (hconst t)
      simpa [BoolLinValue] using he

theorem bool_nonaffine_binary_restriction {n : Nat} (f : (Fin n → Bool) → Bool)
    (hn : ¬ BoolVectorAffine f) :
    ∃ (i j : Fin n) (v : Fin n → Bool), i ≠ j ∧
      ¬ BinaryAffine (fun x y => f (boolWrite (boolWrite v i x) j y)) := by
  classical
  by_contra hc
  apply hn
  apply bool_affine_of_vanishing_squares
  intro i j hij v
  let b (x y : Bool) := f (boolWrite (boolWrite v i x) j y)
  have hb : BinaryAffine b := by
    by_contra h
    exact hc ⟨i,j,v,hij,h⟩
  have hsq : ¬ (((b false false ^^ b false true) ^^ b true false) ^^ b true true) = true :=
    fun h => ((binary_nonaffine_iff_second_difference b).mpr h) hb
  change (((b false false ^^ b false true) ^^ b true false) ^^ b true true) = false
  exact Bool.eq_false_of_not_eq_true hsq

end P10
