import P13.Arity

/-! The word-only part of the one-hole exchange: the leading copy of
z in the next factor allows a left-to-right substitution without
requiring an unguarded substitution of a single block. -/
namespace P13.OneHole
open P11.FixedTyping

variable {A : Type*} {L : Set (Word A)}

private theorem product_with_guard (z : Word A) (blocks : List (Word A × ℕ))
    (h : ∀ b∈blocks, ∃ w, b.1=z*w) :
    ∃ u, (blocks.map Prod.fst).prod*z=z*u := by
  cases blocks with
  | nil => exact ⟨1,by simp⟩
  | cons b blocks =>
    obtain ⟨w,hw⟩ := h b List.mem_cons_self
    exact ⟨w*(blocks.map Prod.fst).prod*z,by simp only [List.map_cons,List.prod_cons,hw,mul_assoc]⟩

/-- A list of individually guarded typed equivalents rewrites in
order. The left guard of each remaining word is used only as part
of the common context, and the final guard is not erased. -/
theorem guarded_blocks (z a : Word A) (blocks : List (Word A × ℕ))
    (leading : ∀ b∈blocks, ∃ w, b.1=z*w)
    (step : ∀ b∈blocks, WordDist L (b.1*z) (a^b.2*z)) :
    WordDist L ((blocks.map Prod.fst).prod*z) (a^(blocks.map Prod.snd).sum*z) := by
  induction blocks with
  | nil => simp only [List.map_nil,List.prod_nil,List.sum_nil,pow_zero,one_mul]; exact .refl _
  | cons b blocks ih =>
    have hlead (q) (hq : q∈blocks) := leading q (List.mem_cons_of_mem _ hq)
    obtain ⟨u,hu⟩ := product_with_guard z blocks hlead
    have hstep := (step b List.mem_cons_self).append_right u
    have hs : WordDist L (b.1*((blocks.map Prod.fst).prod*z))
        (a^b.2*((blocks.map Prod.fst).prod*z)) := by
      rw [hu]
      simpa only [mul_assoc] using hstep
    have ht := (ih hlead (fun q hq => step q (List.mem_cons_of_mem _ hq))).append_left (a^b.2)
    have hf := hs.trans ht
    simpa only [List.map_cons,List.prod_cons,List.sum_cons,pow_add,mul_assoc] using hf


/-- Four crossing pieces with their separate exponents. This form
also applies after changing exactly one of the four indices. -/
theorem guarded_four {z a : Word A} {u₁ u₂ u₃ u₄ : Word A} {k₁ k₂ k₃ k₄ : ℕ}
    (p₁ : ∃ w, u₁=z*w) (p₂ : ∃ w, u₂=z*w) (p₃ : ∃ w, u₃=z*w) (p₄ : ∃ w, u₄=z*w)
    (h₁ : WordDist L (u₁*z) (a^k₁*z)) (h₂ : WordDist L (u₂*z) (a^k₂*z))
    (h₃ : WordDist L (u₃*z) (a^k₃*z)) (h₄ : WordDist L (u₄*z) (a^k₄*z)) :
    WordDist L (u₁*u₂*u₃*u₄*z) (a^(k₁+k₂+k₃+k₄)*z) := by
  let bs := [(u₁,k₁),(u₂,k₂),(u₃,k₃),(u₄,k₄)]
  have hLeading : ∀ b∈bs, ∃ w, b.1=z*w := by
    intro b hb
    simp only [bs,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> assumption
  have hDist : ∀ b∈bs, WordDist L (b.1*z) (a^b.2*z) := by
    intro b hb
    simp only [bs,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> assumption
  simpa only [bs,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,List.sum_cons,
    List.sum_nil,Nat.add_zero,Nat.add_assoc,mul_assoc] using guarded_blocks z a bs hLeading hDist

end P13.OneHole
