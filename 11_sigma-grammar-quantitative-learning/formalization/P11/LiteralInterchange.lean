import P11.CFGInterchangeCut

/-! A cut of a literal concatenation of *indexed* blocks. This is
independent of parsing the literal words back into blocks. -/

namespace P11.FixedTyping.Interchange.Literal

variable {I A : Type*} (word : I → List A)

def render (xs : List I) : List A := xs.flatMap word

@[simp] theorem render_append (xs ys : List I) :
    render word (xs ++ ys) = render word xs ++ render word ys := by
  simp [render]

@[simp] theorem render_nil : render word ([] : List I) = [] := rfl

@[simp] theorem render_cons (x : I) (xs : List I) :
    render word (x :: xs) = word x ++ render word xs := rfl

def piece : Option (I × ℕ) → List I
  | none => []
  | some (i, _) => [i]

def front : Option (I × ℕ) → List A
  | none => []
  | some (i, k) => (word i).take k

def back : Option (I × ℕ) → List A
  | none => []
  | some (i, k) => (word i).drop k

theorem front_back (b : Option (I × ℕ)) :
    front word b ++ back word b = render word (piece b) := by
  cases b with
  | none => rfl
  | some z =>
    rcases z with ⟨i,k⟩
    simp [front,back,piece,List.take_append_drop]

def genuine : Option (I × ℕ) → Prop
  | none => True
  | some (i,k) => 0 < k ∧ k < (word i).length

structure Boundary (xs : List I) (n : ℕ) where
  pre : List I
  post : List I
  split : Option (I × ℕ)
  decompose : xs = pre ++ piece split ++ post
  strict : genuine word split
  offset : (render word pre ++ front word split).length = n

/-- A literal offset at a block boundary has no split block. -/
def boundary (xs : List I) (n : ℕ) (h : n ≤ (render word xs).length) :
    Boundary word xs n := by
  induction xs generalizing n with
  | nil =>
    refine ⟨[],[],none,rfl,trivial,?_⟩
    simpa [front] using (Nat.eq_zero_of_le_zero h).symm
  | cons i xs ih =>
    by_cases h0 : n = 0
    · exact ⟨[],i::xs,none,rfl,trivial,h0.symm⟩
    by_cases hi : n < (word i).length
    · exact ⟨[],xs,some (i,n),rfl,⟨by omega,hi⟩,by simp [front,Nat.min_eq_left hi.le]⟩
    have htail : n-(word i).length ≤ (render word xs).length := by
      simp only [render_cons,List.length_append] at h
      omega
    let c := ih (n-(word i).length) htail
    refine ⟨i::c.pre,c.post,c.split,?_ ,c.strict,?_⟩
    · change i::xs=i::(c.pre ++ piece c.split ++ c.post)
      rw [← c.decompose]
    · rw [render_cons,List.append_assoc,List.length_append,c.offset]
      omega

/-- Start positions simply accumulate literal lengths. -/
def starts : ℕ → List I → List ℕ
  | _, [] => []
  | off, i :: xs => off :: starts (off+(word i).length) xs

theorem starts_lower (off : ℕ) (xs : List I) {j : ℕ}
    (hj : j ∈ starts word off xs) : off ≤ j := by
  induction xs generalizing off with
  | nil => simp [starts] at hj
  | cons i xs ih =>
    simp only [starts,List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact Nat.le_refl _
    · have := ih _ hj
      omega

theorem starts_upper (off : ℕ) (xs : List I) (hp : ∀ i ∈ xs, 0 < (word i).length)
    {j : ℕ} (hj : j ∈ starts word off xs) : j < off+(render word xs).length := by
  induction xs generalizing off with
  | nil => simp [starts] at hj
  | cons i xs ih =>
    simp only [starts,List.mem_cons] at hj
    simp only [render_cons,List.length_append]
    rcases hj with rfl | hj
    · have := hp i (by simp)
      omega
    · have := ih (off+(word i).length) (fun k hk => hp k (by simp [hk])) hj
      omega

@[simp] theorem starts_append (off : ℕ) (xs ys : List I) :
    starts word off (xs ++ ys) =
      starts word off xs ++ starts word (off+(render word xs).length) ys := by
  induction xs generalizing off with
  | nil => simp [starts]
  | cons i xs ih =>
    simp only [List.cons_append,starts,ih,render_cons,List.length_append,Nat.add_assoc]

structure Span (xs : List I) (lo hi : ℕ) where
  pre : List I
  mid : List I
  post : List I
  left : Option (I × ℕ)
  right : Option (I × ℕ)
  decompose : xs = pre ++ piece left ++ mid ++ piece right ++ post
  left_strict : genuine word left
  right_strict : genuine word right
  lower : (render word pre ++ front word left).length = lo
  upper : (render word (pre ++ piece left ++ mid) ++ front word right).length = hi

namespace Span

variable {word} {xs ys : List I} {lo hi : ℕ}

def beforeWord (c : Span word xs lo hi) : List A := render word c.pre ++ front word c.left
def inside (c : Span word xs lo hi) : List A :=
  back word c.left ++ render word c.mid ++ front word c.right
def suffix (c : Span word xs lo hi) : List A := back word c.right ++ render word c.post

theorem splice (c : Span word xs lo hi) (e : Span word ys lo hi)
    (hl : c.left = e.left) (hr : c.right = e.right) :
    c.beforeWord ++ e.inside ++ c.suffix =
      render word (c.pre ++ piece c.left ++ e.mid ++ piece c.right ++ c.post) := by
  simp only [beforeWord,inside,suffix,← hl,← hr,render_append,← front_back,List.append_assoc]

theorem rendered (c : Span word xs lo hi) :
    render word xs = c.beforeWord ++ c.inside ++ c.suffix := by
  rw [c.splice c rfl rfl,← c.decompose]

theorem prefix_length (c : Span word xs lo hi) : c.beforeWord.length = lo := c.lower

theorem inside_length (c : Span word xs lo hi) : c.inside.length = hi-lo := by
  have hu := c.upper
  simp only [render_append,← front_back,List.length_append] at hu
  have hl := c.lower
  simp only [List.length_append] at hl
  simp only [inside,List.length_append]
  omega

/-- A half-open interval containing a start cannot cut twice in
the strict interior of one block. Its two boundaries can be
selected independently once the first partial block has been passed. -/
def ofStart (xs : List I) (lo hi : ℕ) (hh : hi ≤ (render word xs).length)
    (hp : ∀ i ∈ xs, 0 < (word i).length)
    (hs : ∃ j ∈ starts word 0 xs, lo ≤ j ∧ j < hi) :
    Span word xs lo hi := by
  obtain ⟨pre,tail,b,he,hb,hl⟩ := boundary word xs lo (by obtain ⟨j,_,_,_⟩ := hs; omega)
  let off := (render word (pre ++ piece b)).length
  have hoff : off ≤ hi := by
    cases b with
    | none =>
      simp [front] at hl
      simpa [off,piece,hl] using (show lo ≤ hi by obtain ⟨j,_,_,_⟩ := hs; omega)
    | some ik =>
      rcases ik with ⟨i,k⟩
      obtain ⟨j,hj,hjl,hjh⟩ := hs
      rw [he,starts_append,List.mem_append] at hj
      rcases hj with hj | hj
      · simp only [piece,starts_append,List.mem_append] at hj
        have hhi : j ≤ (render word pre).length := by
          rcases hj with hj | hj
          · have hlt := starts_upper word 0 pre (fun x hx => hp x (by rw [he]; simp [hx])) hj
            omega
          · exact (by simpa [starts] using hj : j = (render word pre).length).le
        simp only [front,List.length_append,List.length_take] at hl
        change 0 < k ∧ k < (word i).length at hb
        rw [Nat.min_eq_left hb.2.le] at hl
        omega
      · have hlow := starts_lower word _ tail hj
        dsimp only [off]
        omega
  have htail : hi-off ≤ (render word tail).length := by
    rw [he,render_append,List.length_append] at hh
    dsimp only [off]
    omega
  let c := boundary word tail (hi-off) htail
  refine ⟨pre,c.pre,c.post,b,c.split,?_ ,hb,c.strict,hl,?_⟩
  · rw [he]
    have hh' := congrArg (fun z => (pre ++ piece b) ++ z) c.decompose
    simpa only [List.append_assoc] using hh'
  · have hc := c.offset
    simp only [List.length_append] at hc
    rw [render_append,List.length_append,List.length_append]
    change off + (render word c.pre).length + (front word c.split).length = hi
    omega

end Span
end P11.FixedTyping.Interchange.Literal
