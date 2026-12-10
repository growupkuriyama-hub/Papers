import KuriyamaMathlib.CFG.SoundPrefixedPoint
import KuriyamaMathlib.Distribution.Closure

/-! Paper 09 prop:nonprincipal (b) (Proposition 4.8(b) of the IJFCS version).

`V_n = {a₁,a₂}{k₁,k₂} ∪ 𝒫_n k₁ ∪ 𝒬_n k₂ ∪ a₁ℛ_n ∪ a₂ℛ'_n`, where
`𝒫_0 = {a, p₀}`, `𝒫_{i+1} = 𝒫_i 𝒫_i ∪ {p_{i+1}}`, likewise `𝒬` with
letters `q_i`, and `ℛ`, `ℛ'` over `b` with letters `r_i`, `r'_i`.

We prove a strengthening of (b): for EVERY grammar generating `V_n` that
contains the productions `S → A C`, `A → a₁ | a₂`, `C → k₁ | k₂` with `S`
initial (in particular the grammar `G^V_n` of the proposition), every
context presentation has a context of length at least `2^n` for `A` or
for `C`.  Parts (a) and (c) are not formalized here. -/
namespace KuriyamaMathlib.NonPrincipal
open LeanCfgProject.TCS1
universe v
variable {N : Type v}

inductive VLetter where
  | a | b | a₁ | a₂ | k₁ | k₂
  | p (i : Nat) | q (i : Nat) | r (i : Nat) | r' (i : Nat)
  deriving DecidableEq, Repr

open VLetter

/-- The pointer languages `𝒫_i` over `base` with letters `tag i`. -/
def ptr (base : VLetter) (tag : Nat → VLetter) : Nat → Set (Word VLetter)
  | 0 => {[base], [tag 0]}
  | i + 1 => {w | ∃ u ∈ ptr base tag i, ∃ v ∈ ptr base tag i, w = u ++ v} ∪ {[tag (i + 1)]}

def Vlang (n : Nat) : Set (Word VLetter) :=
  {w | ∃ x y, (x = a₁ ∨ x = a₂) ∧ (y = k₁ ∨ y = k₂) ∧ w = [x, y]} ∪
  {w | ∃ u ∈ ptr a p n, w = u ++ [k₁]} ∪
  {w | ∃ u ∈ ptr a q n, w = u ++ [k₂]} ∪
  {w | ∃ u ∈ ptr b r n, w = a₁ :: u} ∪
  {w | ∃ u ∈ ptr b r' n, w = a₂ :: u}

theorem ptr_letters (base : VLetter) (tag : Nat → VLetter) :
    ∀ (i : Nat) (w : Word VLetter), w ∈ ptr base tag i →
      ∀ c ∈ w, c = base ∨ ∃ j, c = tag j := by
  intro i
  induction i with
  | zero =>
    intro w hw c hc
    rcases hw with rfl | rfl
    · simp at hc
      exact Or.inl hc
    · simp at hc
      exact Or.inr ⟨0, hc⟩
  | succ i ih =>
    intro w hw c hc
    rcases hw with ⟨u, hu, v, hv, rfl⟩ | rfl
    · rcases List.mem_append.mp hc with h | h
      · exact ih u hu c h
      · exact ih v hv c h
    · simp at hc
      exact Or.inr ⟨i + 1, hc⟩

theorem not_mem_ptr (base : VLetter) (tag : Nat → VLetter) (i : Nat) (w : Word VLetter)
    (hw : w ∈ ptr base tag i) (c : VLetter) (hb : c ≠ base) (ht : ∀ j, c ≠ tag j) :
    c ∉ w := by
  intro hc
  rcases ptr_letters base tag i w hw c hc with h | ⟨j, h⟩
  · exact hb h
  · exact ht j h

theorem replicate_mem_ptr (base : VLetter) (tag : Nat → VLetter) :
    ∀ i, List.replicate (2 ^ i) base ∈ ptr base tag i := by
  intro i
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    refine Or.inl ⟨_, ih, _, ih, ?_⟩
    rw [List.replicate_append_replicate]
    congr 1
    rw [Nat.pow_succ]
    omega

theorem ptr_base_only (base : VLetter) (tag : Nat → VLetter) (htag : ∀ j, tag j ≠ base) :
    ∀ (i : Nat) (w : Word VLetter), w ∈ ptr base tag i → (∀ c ∈ w, c = base) →
      w = List.replicate (2 ^ i) base := by
  intro i
  induction i with
  | zero =>
    intro w hw hall
    rcases hw with rfl | rfl
    · rfl
    · exact absurd (hall _ (by simp)) (htag 0)
  | succ i ih =>
    intro w hw hall
    rcases hw with ⟨u, hu, v, hv, rfl⟩ | rfl
    · have h₁ := ih u hu (fun c hc => hall c (List.mem_append_left _ hc))
      have h₂ := ih v hv (fun c hc => hall c (List.mem_append_right _ hc))
      rw [h₁, h₂, List.replicate_append_replicate]
      congr 1
      rw [Nat.pow_succ]
      omega
    · exact absurd (hall _ (by simp)) (htag (i + 1))

/-- `𝒫_i ∩ 𝒬_i = {a^{2^i}}` (and likewise for `ℛ`, `ℛ'`). -/
theorem ptr_inter (base : VLetter) (tag tag' : Nat → VLetter)
    (htag : ∀ j, tag j ≠ base) (hdis : ∀ j j', tag j ≠ tag' j') (i : Nat) (w : Word VLetter)
    (h₁ : w ∈ ptr base tag i) (h₂ : w ∈ ptr base tag' i) :
    w = List.replicate (2 ^ i) base := by
  apply ptr_base_only base tag htag i w h₁
  intro c hc
  rcases ptr_letters base tag i w h₁ c hc with h | ⟨j, h⟩
  · exact h
  · rcases ptr_letters base tag' i w h₂ c hc with h' | ⟨j', h'⟩
    · exact h'
    · exact absurd (h.symm.trans h') (hdis j j')

/-- A letter that occurs once on the right occurs at the same place on the
left. -/
theorem split_unique {α : Type _} (c : α) :
    ∀ (p u q v : List α), c ∉ u → c ∉ v → p ++ c :: q = u ++ c :: v → p = u ∧ q = v := by
  intro p
  induction p with
  | nil =>
    intro u q v hu hv h
    cases u with
    | nil =>
      have h' : c :: q = c :: v := h
      exact ⟨rfl, (List.cons.inj h').2⟩
    | cons d u =>
      have h' : c :: q = d :: (u ++ c :: v) := h
      exact (hu (by rw [(List.cons.inj h').1]; simp)).elim
  | cons e p ih =>
    intro u q v hu hv h
    cases u with
    | nil =>
      have h' : e :: (p ++ c :: q) = c :: v := h
      exact (hv (by rw [← (List.cons.inj h').2]; simp)).elim
    | cons d u =>
      have h' : e :: (p ++ c :: q) = d :: (u ++ c :: v) := h
      obtain ⟨h₁, h₂⟩ := List.cons.inj h'
      have hu' : c ∉ u := fun hm => hu (List.mem_cons_of_mem d hm)
      obtain ⟨h₃, h₄⟩ := ih u q v hu' hv h₂
      exact ⟨by rw [h₁, h₃], h₄⟩

theorem mem_of_split {α : Type _} {c : α} {p q w : List α} (h : p ++ [c] ++ q = w) : c ∈ w := by
  rw [← h]
  simp

/-- Contexts of `a₁` in `V_n`. -/
theorem ctx_a₁ (n : Nat) (pre post : Word VLetter) (h : pre ++ [a₁] ++ post ∈ Vlang n) :
    pre = [] ∧ (post = [k₁] ∨ post = [k₂] ∨ post ∈ ptr b r n) := by
  rcases h with ((((⟨x, y, hx, hy, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩)
  · rcases hx with rfl | rfl
    · have hs := split_unique a₁ pre [] post [y] (by simp) (by rcases hy with rfl | rfl <;> simp)
        (by simpa using he)
      refine ⟨hs.1, ?_⟩
      rw [hs.2]
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hm := mem_of_split he
      rcases hy with rfl | rfl <;> simp at hm
  · have hm := mem_of_split he
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact absurd hm (not_mem_ptr a p n u hu a₁ (by decide) (fun j => by simp))
    · cases hm
  · have hm := mem_of_split he
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact absurd hm (not_mem_ptr a q n u hu a₁ (by decide) (fun j => by simp))
    · cases hm
  · have hs := split_unique a₁ pre [] post u (by simp)
      (not_mem_ptr b r n u hu a₁ (by decide) (fun j => by simp)) (by simpa using he)
    exact ⟨hs.1, Or.inr (Or.inr (by rw [hs.2]; exact hu))⟩
  · have hm := mem_of_split he
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact absurd hm (not_mem_ptr b r' n u hu a₁ (by decide) (fun j => by simp))

/-- Contexts of `a₂` in `V_n`. -/
theorem ctx_a₂ (n : Nat) (pre post : Word VLetter) (h : pre ++ [a₂] ++ post ∈ Vlang n) :
    pre = [] ∧ (post = [k₁] ∨ post = [k₂] ∨ post ∈ ptr b r' n) := by
  rcases h with ((((⟨x, y, hx, hy, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩)
  · rcases hx with rfl | rfl
    · have hm := mem_of_split he
      rcases hy with rfl | rfl <;> simp at hm
    · have hs := split_unique a₂ pre [] post [y] (by simp) (by rcases hy with rfl | rfl <;> simp)
        (by simpa using he)
      refine ⟨hs.1, ?_⟩
      rw [hs.2]
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · have hm := mem_of_split he
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact absurd hm (not_mem_ptr a p n u hu a₂ (by decide) (fun j => by simp))
    · cases hm
  · have hm := mem_of_split he
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact absurd hm (not_mem_ptr a q n u hu a₂ (by decide) (fun j => by simp))
    · cases hm
  · have hm := mem_of_split he
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact absurd hm (not_mem_ptr b r n u hu a₂ (by decide) (fun j => by simp))
  · have hs := split_unique a₂ pre [] post u (by simp)
      (not_mem_ptr b r' n u hu a₂ (by decide) (fun j => by simp)) (by simpa using he)
    exact ⟨hs.1, Or.inr (Or.inr (by rw [hs.2]; exact hu))⟩

/-- Contexts of `k₁` in `V_n`. -/
theorem ctx_k₁ (n : Nat) (pre post : Word VLetter) (h : pre ++ [k₁] ++ post ∈ Vlang n) :
    post = [] ∧ (pre = [a₁] ∨ pre = [a₂] ∨ pre ∈ ptr a p n) := by
  rcases h with ((((⟨x, y, hx, hy, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩)
  · rcases hy with rfl | rfl
    · have hs := split_unique k₁ pre [x] post [] (by rcases hx with rfl | rfl <;> simp) (by simp)
        (by simpa using he)
      refine ⟨hs.2, ?_⟩
      rw [hs.1]
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hm := mem_of_split he
      rcases hx with rfl | rfl <;> simp at hm
  · have hs := split_unique k₁ pre u post []
      (not_mem_ptr a p n u hu k₁ (by decide) (fun j => by simp)) (by simp) (by simpa using he)
    exact ⟨hs.2, Or.inr (Or.inr (by rw [hs.1]; exact hu))⟩
  · have hm := mem_of_split he
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact absurd hm (not_mem_ptr a q n u hu k₁ (by decide) (fun j => by simp))
    · cases hm
  · have hm := mem_of_split he
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact absurd hm (not_mem_ptr b r n u hu k₁ (by decide) (fun j => by simp))
  · have hm := mem_of_split he
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact absurd hm (not_mem_ptr b r' n u hu k₁ (by decide) (fun j => by simp))

/-- Contexts of `k₂` in `V_n`. -/
theorem ctx_k₂ (n : Nat) (pre post : Word VLetter) (h : pre ++ [k₂] ++ post ∈ Vlang n) :
    post = [] ∧ (pre = [a₁] ∨ pre = [a₂] ∨ pre ∈ ptr a q n) := by
  rcases h with ((((⟨x, y, hx, hy, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩)
  · rcases hy with rfl | rfl
    · have hm := mem_of_split he
      rcases hx with rfl | rfl <;> simp at hm
    · have hs := split_unique k₂ pre [x] post [] (by rcases hx with rfl | rfl <;> simp) (by simp)
        (by simpa using he)
      refine ⟨hs.2, ?_⟩
      rw [hs.1]
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · have hm := mem_of_split he
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact absurd hm (not_mem_ptr a p n u hu k₂ (by decide) (fun j => by simp))
    · cases hm
  · have hs := split_unique k₂ pre u post []
      (not_mem_ptr a q n u hu k₂ (by decide) (fun j => by simp)) (by simp) (by simpa using he)
    exact ⟨hs.2, Or.inr (Or.inr (by rw [hs.1]; exact hu))⟩
  · have hm := mem_of_split he
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact absurd hm (not_mem_ptr b r n u hu k₂ (by decide) (fun j => by simp))
  · have hm := mem_of_split he
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact absurd hm (not_mem_ptr b r' n u hu k₂ (by decide) (fun j => by simp))

theorem xa_mem_p (n : Nat) : List.replicate (2 ^ n) a ++ [k₁] ∈ Vlang n :=
  Or.inl (Or.inl (Or.inl (Or.inr ⟨_, replicate_mem_ptr a p n, rfl⟩)))

theorem xa_mem_q (n : Nat) : List.replicate (2 ^ n) a ++ [k₂] ∈ Vlang n :=
  Or.inl (Or.inl (Or.inr ⟨_, replicate_mem_ptr a q n, rfl⟩))

theorem zb_mem_r (n : Nat) : a₁ :: List.replicate (2 ^ n) b ∈ Vlang n :=
  Or.inl (Or.inr ⟨_, replicate_mem_ptr b r n, rfl⟩)

theorem zb_mem_r' (n : Nat) : a₂ :: List.replicate (2 ^ n) b ∈ Vlang n :=
  Or.inr ⟨_, replicate_mem_ptr b r' n, rfl⟩

/-- `xz ∉ V_n` for `x = a^{2^n}`, `z = b^{2^n}`. -/
theorem xz_not_mem (n : Nat) :
    List.replicate (2 ^ n) a ++ List.replicate (2 ^ n) b ∉ Vlang n := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by omega⟩
  rw [hm]
  have hb : b ∈ List.replicate (m + 1) a ++ List.replicate (m + 1) b := by simp
  rintro ((((⟨x, y, hx, hy, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩)
  · have : b ∈ [x, y] := he ▸ hb
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at this
  · have hk : k₁ ∈ List.replicate (m + 1) a ++ List.replicate (m + 1) b := by
      rw [he]
      simp
    simp at hk
  · have hk : k₂ ∈ List.replicate (m + 1) a ++ List.replicate (m + 1) b := by
      rw [he]
      simp
    simp at hk
  · have hh := congrArg List.head? he
    simp [List.replicate_succ] at hh
  · have hh := congrArg List.head? he
    simp [List.replicate_succ] at hh

/-- Proposition 4.8(b), strengthened: every context presentation of `V_n`
on a grammar with the productions `S → A C`, `A → a₁ | a₂`, `C → k₁ | k₂`
(`S` initial) uses a context of length at least `2^n` for `A` or `C`. -/
theorem nonprincipal_context_lower_bound (R : MixedRules N VLetter) (I : Set N)
    (S A C : N) (n : Nat)
    (hL : grammarLanguage R I = Vlang n) (hS : S ∈ I)
    (hSAC : R S [Sum.inl A, Sum.inl C])
    (hA₁ : R A [Sum.inr a₁]) (hA₂ : R A [Sum.inr a₂])
    (hC₁ : R C [Sum.inr k₁]) (hC₂ : R C [Sum.inr k₂])
    (Ctx : N → Set (Context VLetter))
    (hX : SoundPrefixedPoint R I (fun B => exemplars (grammarLanguage R I) (Ctx B))) :
    ∃ B, (B = A ∨ B = C) ∧ ∃ c ∈ Ctx B, 2 ^ n ≤ c.1.length + c.2.length := by
  set L := grammarLanguage R I with hLdef
  set X : N → Set (Word VLetter) := fun B => exemplars L (Ctx B) with hXdef
  have hcl := hX.1
  have hsound := ((spp_iff R I X).mp hX).2 S hS
  have hterm : ∀ (B : N) (c : VLetter), R B [Sum.inr c] → [c] ∈ X B := by
    intro B c hr
    exact hcl B ⟨[Sum.inr c], hr, ⟨[], rfl, rfl⟩⟩
  have hprod : ∀ w ∈ X A, ∀ u ∈ X C, w ++ u ∈ Vlang n := by
    intro w hw u hu
    rw [← hL]
    exact hsound (hcl S ⟨_, hSAC, ⟨w, u, rfl, hw, ⟨u, [], by simp, hu, rfl⟩⟩⟩)
  have ha₁ := hterm A a₁ hA₁
  have ha₂ := hterm A a₂ hA₂
  have hk₁ := hterm C k₁ hC₁
  have hk₂ := hterm C k₂ hC₂
  by_cases hx : List.replicate (2 ^ n) a ∈ X A
  · -- then `z` must be excluded from `X C`
    have hz : List.replicate (2 ^ n) b ∉ X C := fun hz => xz_not_mem n (hprod _ hx _ hz)
    obtain ⟨c, hc, hrej⟩ : ∃ c ∈ Ctx C, c.1 ++ List.replicate (2 ^ n) b ++ c.2 ∉ L := by
      by_contra h
      push_neg at h
      exact hz h
    have h₁ : c.1 ++ [k₁] ++ c.2 ∈ Vlang n := by rw [← hL]; exact hk₁ c hc
    have h₂ : c.1 ++ [k₂] ++ c.2 ∈ Vlang n := by rw [← hL]; exact hk₂ c hc
    obtain ⟨hpost, hpre₁⟩ := ctx_k₁ n c.1 c.2 h₁
    obtain ⟨_, hpre₂⟩ := ctx_k₂ n c.1 c.2 h₂
    refine ⟨C, Or.inr rfl, c, hc, ?_⟩
    rw [hL, hpost] at hrej
    rcases hpre₁ with he | he | hP
    · exact (hrej (by rw [he]; simpa using zb_mem_r n)).elim
    · exact (hrej (by rw [he]; simpa using zb_mem_r' n)).elim
    · rcases hpre₂ with he | he | hQ
      · exact (hrej (by rw [he]; simpa using zb_mem_r n)).elim
      · exact (hrej (by rw [he]; simpa using zb_mem_r' n)).elim
      · have he := ptr_inter a p q (fun j => by simp) (fun j j' => by simp) n c.1 hP hQ
        rw [he]
        simp only [List.length_replicate]
        omega
  · obtain ⟨c, hc, hrej⟩ : ∃ c ∈ Ctx A, c.1 ++ List.replicate (2 ^ n) a ++ c.2 ∉ L := by
      by_contra h
      push_neg at h
      exact hx h
    have h₁ : c.1 ++ [a₁] ++ c.2 ∈ Vlang n := by rw [← hL]; exact ha₁ c hc
    have h₂ : c.1 ++ [a₂] ++ c.2 ∈ Vlang n := by rw [← hL]; exact ha₂ c hc
    obtain ⟨hpre, hpost₁⟩ := ctx_a₁ n c.1 c.2 h₁
    obtain ⟨_, hpost₂⟩ := ctx_a₂ n c.1 c.2 h₂
    refine ⟨A, Or.inl rfl, c, hc, ?_⟩
    rw [hL, hpre] at hrej
    rcases hpost₁ with he | he | hR
    · exact (hrej (by rw [he]; simpa using xa_mem_p n)).elim
    · exact (hrej (by rw [he]; simpa using xa_mem_q n)).elim
    · rcases hpost₂ with he | he | hR'
      · exact (hrej (by rw [he]; simpa using xa_mem_p n)).elim
      · exact (hrej (by rw [he]; simpa using xa_mem_q n)).elim
      · have he := ptr_inter b r r' (fun j => by simp) (fun j j' => by simp) n c.2 hR hR'
        rw [he]
        simp only [List.length_replicate]
        omega

end KuriyamaMathlib.NonPrincipal
