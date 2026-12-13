import P11.LiteralInterchange

namespace P11.FixedTyping.Interchange.Literal

open P11.FixedTyping.BinaryCFG

variable {I A : Type*} {word : I → List A}

@[simp] theorem starts_length (off : ℕ) (xs : List I) :
    (starts word off xs).length = xs.length := by
  induction xs generalizing off <;> simp_all [starts]

theorem starts_nodup (off : ℕ) (xs : List I)
    (hp : ∀ i ∈ xs, 0 < (word i).length) : (starts word off xs).Nodup := by
  induction xs generalizing off with
  | nil => simp [starts]
  | cons i xs ih =>
    simp only [starts,List.nodup_cons]
    refine ⟨?_,ih _ (fun x hx => hp x (List.mem_cons_of_mem _ hx))⟩
    intro h
    have hh := starts_lower word _ _ h
    have hp' := hp i List.mem_cons_self
    omega

/-- Disjoint starts, with fixed exterior words ignored. -/
def marks (word : I → List A) (off : ℕ) (xs : List I) : Finset ℕ :=
  (starts word off xs).toFinset

theorem marks_card (off : ℕ) (xs : List I) (hp : ∀ i ∈ xs, 0 < (word i).length) :
    (marks word off xs).card = xs.length := by
  rw [marks,List.toFinset_card_of_nodup (starts_nodup off xs hp),starts_length]

theorem marks_upper (off : ℕ) (xs : List I) (hp : ∀ i ∈ xs, 0 < (word i).length)
    {j : ℕ} (hj : j ∈ marks word off xs) : j < off+(render word xs).length :=
  starts_upper word off xs hp (List.mem_toFinset.mp hj)

theorem marks_lower (off : ℕ) (xs : List I) {j : ℕ} (hj : j ∈ marks word off xs) :
    off ≤ j := starts_lower word off xs (List.mem_toFinset.mp hj)

namespace Span

variable {xs : List I} {lo hi : ℕ}

theorem geometry (c : Span word xs lo hi) :
    lo ≤ (render word (c.pre ++ piece c.left)).length ∧
    hi = (render word (c.pre ++ piece c.left)).length +
        (render word c.mid).length + (front word c.right).length := by
  have hl := c.lower
  have hu := c.upper
  simp only [render_append,List.length_append] at hl hu ⊢
  have h := congrArg List.length (front_back word c.left)
  simp only [List.length_append] at h
  omega

/-- The only marked start which can be inside the cut without its
whole block being inside is the start of a split right boundary. -/
theorem count (c : Span word xs lo hi) (off : ℕ)
    (hp : ∀ i ∈ xs, 0 < (word i).length) :
    (intervalMarks (marks word off xs) (off+lo) (hi-lo)).card =
      c.mid.length + (piece c.right).length := by
  let pr := c.pre ++ piece c.left
  let mr := c.mid ++ piece c.right
  let start := off+(render word pr).length
  have he : xs = pr ++ mr ++ c.post := by
    simpa only [pr,mr,List.append_assoc] using c.decompose
  have hd : lo ≤ hi := by obtain ⟨h₁,h₂⟩ := c.geometry; omega
  have hf (i : I) (h : i ∈ pr ++ mr ++ c.post) := hp i (he ▸ h)
  have hleft : ∀ j ∈ marks word off pr, j < off+lo := by
    intro j hj
    change j ∈ (starts word off (c.pre ++ piece c.left)).toFinset at hj
    rw [List.mem_toFinset,starts_append,List.mem_append] at hj
    rcases hj with h | h
    · have hb := starts_upper word off c.pre (fun i hi => hf i (by simp [pr,hi])) h
      have hl := c.lower
      simp only [List.length_append] at hl
      omega
    · have hl := c.lower
      cases hc : c.left with
      | none => simp [hc,piece,starts] at h
      | some ik =>
        rcases ik with ⟨i,k⟩
        have hstrict := c.left_strict
        rw [hc] at hstrict hl
        change 0 < k ∧ k < (word i).length at hstrict
        simp only [front,List.length_append,List.length_take,Nat.min_eq_left hstrict.2.le] at hl
        have hu : j = off+(render word c.pre).length := by simpa [hc,piece,starts] using h
        omega
  have hins : ∀ j ∈ marks word start mr, off+lo ≤ j ∧ j < off+hi := by
    intro j hj
    have hlow := marks_lower _ _ hj
    obtain ⟨hg₁,hg₂⟩ := c.geometry
    have hlow' : off+lo ≤ j := by dsimp [start,pr] at hlow; omega
    refine ⟨hlow',?_⟩
    change j ∈ (starts word start (c.mid ++ piece c.right)).toFinset at hj
    rw [List.mem_toFinset,starts_append,List.mem_append] at hj
    rcases hj with hj | hj
    · have hu := starts_upper word start c.mid (fun i hi => hf i (by simp [mr,hi])) hj
      dsimp [start,pr] at hu
      omega
    · cases hc : c.right with
      | none => simp [hc,piece,starts] at hj
      | some ik =>
        rcases ik with ⟨i,k⟩
        have hstrict := c.right_strict
        rw [hc] at hstrict hg₂
        change 0 < k ∧ k < (word i).length at hstrict
        simp only [front,List.length_take,Nat.min_eq_left hstrict.2.le] at hg₂
        have hu : j = start+(render word c.mid).length := by simpa [hc,piece,starts] using hj
        dsimp [start,pr] at hu
        omega
  have hright : ∀ j ∈ marks word (start+(render word mr).length) c.post, off+hi ≤ j := by
    intro j hj
    have hj' := marks_lower _ _ hj
    have hg := c.geometry.2
    have h := congrArg List.length (front_back word c.right)
    simp only [List.length_append] at h
    have hp' : (render word mr).length = (render word c.mid).length + (render word (piece c.right)).length := by simp [mr]
    change off + (render word (c.pre ++ piece c.left)).length + (render word mr).length ≤ j at hj'
    rw [hp'] at hj'
    omega
  have he' : intervalMarks (marks word off xs) (off+lo) (hi-lo) = marks word start mr := by
    ext j
    rw [intervalMarks,Finset.mem_filter,he]
    have hj : j ∈ marks word off (pr ++ mr ++ c.post) ↔
        j ∈ marks word off pr ∨ j ∈ marks word start mr ∨
          j ∈ marks word (start+(render word mr).length) c.post := by
      simp [marks,starts_append,start,Nat.add_assoc,or_assoc]
    rw [hj]
    constructor
    · rintro ⟨(h | h | h),hlo,hhi⟩
      · have hh := hleft _ h; omega
      · exact h
      · have hh := hright _ h; omega
    · intro h
      obtain ⟨hlo,hhi⟩ := hins _ h
      exact ⟨Or.inr (Or.inl h),hlo,by omega⟩
  rw [he',marks_card _ _ (fun i hi => hf i (by simp [hi]))]
  simp [mr]

end Span
end P11.FixedTyping.Interchange.Literal
