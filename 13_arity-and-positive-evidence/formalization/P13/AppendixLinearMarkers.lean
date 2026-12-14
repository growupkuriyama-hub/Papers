import P13.Arity

/-! Appendix A.2. The physical offsets of the two marked letters
identify the index of a word, while their distance identifies
the word when both lie in a substituted factor. -/
namespace P13.AppendixLinear
open P11.FixedTyping
variable {A : Type*} [DecidableEq A]

def markAt (d : A) : ℕ→List A→List ℕ
  | _, [] => []
  | n, a::as => if a=d then n::markAt d (n+1) as else markAt d (n+1) as

theorem mark_append (d : A) (n : ℕ) (u v : List A) :
    markAt d n (u++v)=markAt d n u++markAt d (n+u.length) v := by
  induction u generalizing n with
  | nil => simp [markAt]
  | cons a u ih =>
    have h : n+1+u.length=n+(u.length+1) := by omega
    by_cases he : a=d <;> simp [markAt,he,ih,h]

theorem mark_shift (d : A) (n k : ℕ) (u : List A) :
    markAt d (n+k) u=(markAt d n u).map (· + k) := by
  induction u generalizing n with
  | nil => rfl
  | cons a u ih =>
    have h : n+k+1=n+1+k := by omega
    by_cases e : a=d <;> simp [markAt,h,e,ih]

theorem mark_replicate_ne {a d : A} (h : a≠d) (n k : ℕ) :
    markAt d n (List.replicate k a)=[] := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,markAt,h,ih]

def targetWord (a d : A) (M q i : ℕ) : List A :=
  List.replicate i a ++ d::(List.replicate (M+2*(q-i)) a++d::List.replicate i a)

def width (M q : ℕ) : ℕ := M+2*q+2

omit [DecidableEq A] in
theorem word_length (a d : A) (M q i : ℕ) (hi : i≤q) :
    (targetWord a d M q i).length=width M q := by
  simp only [targetWord,width,List.length_append,List.length_cons,List.length_replicate]
  omega

theorem word_marks {a d : A} (hne : a≠d) (M q i : ℕ) (hi : i≤q) :
    markAt d 0 (targetWord a d M q i)=[i,width M q-1-i] := by
  simp only [targetWord,width,mark_append,mark_replicate_ne hne,
    List.length_replicate,List.nil_append,zero_add,markAt,if_true]
  congr 2
  omega

theorem one_marker_names {a d : A} (hne : a≠d) (M q : ℕ) {i j : ℕ} (hi : i≤q) (hj : j≤q)
    {p : ℕ} (hI : p∈markAt d 0 (targetWord a d M q i))
    (hJ : p∈markAt d 0 (targetWord a d M q j)) : i=j := by
  rw [word_marks hne M q i hi] at hI
  rw [word_marks hne M q j hj] at hJ
  simp at hI hJ
  unfold width at *
  rcases hI with he|he <;> rcases hJ with hf|hf <;> omega

theorem target_injective {a d : A} (hne : a≠d) (M q : ℕ) {i j : ℕ} (hi : i≤q) (hj : j≤q)
    (h : targetWord a d M q i=targetWord a d M q j) : i=j := by
  have hM := congrArg (markAt d 0) h
  exact one_marker_names hne M q hi hj
    (by rw [word_marks hne M q i hi]; exact List.mem_cons_self)
    (by rw [←hM,word_marks hne M q i hi]; exact List.mem_cons_self)

theorem suffix_erase {X : Type*} {p x y q : List X}
    (h : p++x++q=p++y++q) : x=y := by
  exact List.append_cancel_right (List.append_cancel_left (by simpa only [List.append_assoc] using h))

theorem exterior_marker_forces {a d : A} (hne : a≠d) (M q : ℕ) {i j : ℕ} (hi : i≤q) (hj : j≤q)
    {p x y r : List A}
    (hx : p++x++r=targetWord a d M q i) (hy : p++y++r=targetWord a d M q j)
    (h : markAt d 0 p≠[] ∨ markAt d 0 r≠[]) : x=y := by
  have hL : x.length=y.length := by
    have hX := congrArg List.length hx
    have hY := congrArg List.length hy
    rw [word_length a d M q i hi] at hX
    rw [word_length a d M q j hj] at hY
    simp only [List.length_append] at hX hY
    omega
  have hE : i=j := by
    rcases h with h|h
    · cases he : markAt d 0 p with
      | nil => exact (h he).elim
      | cons v vs =>
        refine one_marker_names hne M q hi hj (p:=v) ?_ ?_
        · rw [←hx,mark_append,mark_append,he]
          exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
        · rw [←hy,mark_append,mark_append,he]
          exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · cases he : markAt d 0 r with
      | nil => exact (h he).elim
      | cons v vs =>
        let w := v+(p++x).length
        refine one_marker_names hne M q hi hj (p:=w) ?_ ?_
        · rw [←hx,mark_append,zero_add,←zero_add (p++x).length,mark_shift,he]
          exact List.mem_append_right _ (by simp [w])
        · have hh : (p++y).length=(p++x).length := by simp [hL]
          rw [←hy,mark_append,zero_add,hh,←zero_add (p++x).length,mark_shift,he]
          exact List.mem_append_right _ (by simp [w])
  exact suffix_erase (hx.trans (hE.symm ▸ hy.symm))

end P13.AppendixLinear
