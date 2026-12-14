import KuriyamaMathlib.Paper09.NonPrincipalGrammar

/-! Paper 09 prop:nonprincipal (c) (Proposition 4.8(c), IJFCS numbering).

The grammar obtained from `G^V_n` by deleting `A` and replacing `S → A C`
by `S → a₁ C | a₂ C` has a context presentation with `ρ = 2`,
`|N| = 4n+6` (the type `WNT n`) and `ℓ = n+1`:
`S : (ε,ε)`; `C : (a₁,ε), (a₂,ε)`;
`𝒫_i : (ε, p_i p_{i+1} ⋯ p_{n-1} k₁)`; `𝒬_i : (ε, q_i ⋯ q_{n-1} k₂)`;
`ℛ_i : (a₁ r_{n-1} ⋯ r_i, ε)`; `ℛ'_i : (a₂ r'_{n-1} ⋯ r'_i, ε)`
(for `i = n` these are `(ε,k₁)`, `(ε,k₂)`, `(a₁,ε)`, `(a₂,ε)`). -/
namespace KuriyamaMathlib.NonPrincipal
open LeanCfgProject.TCS1
open VLetter

/-! Pointer words: suffixes of tags, parsing and reversal. -/

/-- `tags tag i m = [tag i, tag (i+1), …, tag (i+m-1)]`. -/
def tags (tag : Nat → VLetter) (i m : Nat) : Word VLetter :=
  (List.range m).map (fun j => tag (i + j))

theorem tags_zero (tag : Nat → VLetter) (i : Nat) : tags tag i 0 = [] := rfl

theorem tags_succ (tag : Nat → VLetter) (i m : Nat) :
    tags tag i (m + 1) = tags tag i m ++ [tag (i + m)] := by
  simp [tags, List.range_succ]

theorem tags_length (tag : Nat → VLetter) (i m : Nat) : (tags tag i m).length = m := by
  simp [tags]

theorem tag_mem_tags (tag : Nat → VLetter) (i m : Nat) (hm : 0 < m) : tag i ∈ tags tag i m :=
  List.mem_map.mpr ⟨0, List.mem_range.mpr hm, by simp⟩

theorem ptr_ne_nil (base : VLetter) (tag : Nat → VLetter) :
    ∀ (i : Nat) (w : Word VLetter), w ∈ ptr base tag i → w ≠ [] := by
  intro i
  induction i with
  | zero =>
    intro w hw
    rcases hw with rfl | rfl <;> simp
  | succ i ih =>
    intro w hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩ | rfl
    · intro h
      exact ih u hu (List.append_eq_nil_iff.mp h).1
    · simp

theorem ptr_letters_le (base : VLetter) (tag : Nat → VLetter) :
    ∀ (i : Nat) (w : Word VLetter), w ∈ ptr base tag i →
      ∀ c ∈ w, c = base ∨ ∃ j ≤ i, c = tag j := by
  intro i
  induction i with
  | zero =>
    intro w hw c hc
    rcases hw with rfl | rfl
    · simp at hc
      exact Or.inl hc
    · simp at hc
      exact Or.inr ⟨0, le_refl 0, hc⟩
  | succ i ih =>
    intro w hw c hc
    rcases hw with ⟨u, hu, v, hv, rfl⟩ | rfl
    · rcases List.mem_append.mp hc with h | h
      · rcases ih u hu c h with h' | ⟨j, hj, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨j, by omega, h'⟩
      · rcases ih v hv c h with h' | ⟨j, hj, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨j, by omega, h'⟩
    · simp at hc
      exact Or.inr ⟨i + 1, le_refl _, hc⟩

/-- A word of `ptr j` ending with `tag j` is `tag j` itself. -/
theorem ptr_last_tag (base : VLetter) (tag : Nat → VLetter)
    (htag : ∀ j, tag j ≠ base) (hinj : ∀ i j, tag i = tag j → i = j)
    (j : Nat) (v : Word VLetter) (h : v ++ [tag j] ∈ ptr base tag j) : v = [] := by
  cases j with
  | zero =>
    rcases h with h | h
    · have hm : tag 0 ∈ [base] := by rw [← h]; simp
      simp only [List.mem_singleton] at hm
      exact absurd hm (htag 0)
    · have hl := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hl
      exact List.length_eq_zero_iff.mp (by omega)
  | succ j =>
    rcases h with ⟨u, hu, w, hw, he⟩ | h
    · have hm : tag (j + 1) ∈ u ++ w := by rw [← he]; simp
      rcases List.mem_append.mp hm with hm | hm
      · rcases ptr_letters_le base tag j u hu _ hm with h' | ⟨j', hj', h'⟩
        · exact absurd h' (htag _)
        · have := hinj _ _ h'
          omega
      · rcases ptr_letters_le base tag j w hw _ hm with h' | ⟨j', hj', h'⟩
        · exact absurd h' (htag _)
        · have := hinj _ _ h'
          omega
    · have hl := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hl
      exact List.length_eq_zero_iff.mp (by omega)

/-- Parsing: `y p_i ⋯ p_{i+m-1} ∈ 𝒫_{i+m}` forces `y ∈ 𝒫_i`. -/
theorem ptr_parse (base : VLetter) (tag : Nat → VLetter)
    (htag : ∀ j, tag j ≠ base) (hinj : ∀ i j, tag i = tag j → i = j) (i : Nat) :
    ∀ (m : Nat) (y : Word VLetter), y ++ tags tag i m ∈ ptr base tag (i + m) →
      y ∈ ptr base tag i := by
  intro m
  induction m with
  | zero =>
    intro y h
    simpa [tags_zero] using h
  | succ m ih =>
    intro y h
    have h' : y ++ tags tag i m ++ [tag (i + m)] ∈ ptr base tag (i + m + 1) := by
      have h0 := h
      rw [tags_succ, ← List.append_assoc] at h0
      exact h0
    rcases h' with ⟨u, hu, v, hv, he⟩ | h1
    · have hvne := ptr_ne_nil base tag _ v hv
      rcases List.eq_nil_or_concat v with rfl | ⟨v', e, rfl⟩
      · exact absurd rfl hvne
      · have he2 : (y ++ tags tag i m) ++ [tag (i + m)] = (u ++ v') ++ [e] := by
          rw [he]
          simp
        obtain ⟨h₁, h₂⟩ := List.append_inj' he2 rfl
        have hte : tag (i + m) = e := (List.cons.inj h₂).1
        subst hte
        have hv' : v' ++ [tag (i + m)] ∈ ptr base tag (i + m) := by simpa using hv
        have hv0 := ptr_last_tag base tag htag hinj (i + m) v' hv'
        subst hv0
        apply ih y
        rw [h₁]
        simpa using hu
    · obtain ⟨_, h₂⟩ := List.append_inj' (h1.trans (List.nil_append _).symm) rfl
      have := hinj _ _ (List.cons.inj h₂).1
      omega

theorem ptr_extend (base : VLetter) (tag : Nat → VLetter) (i : Nat) :
    ∀ (m : Nat) (y : Word VLetter), y ∈ ptr base tag i →
      y ++ tags tag i m ∈ ptr base tag (i + m) := by
  intro m
  induction m with
  | zero =>
    intro y hy
    simpa [tags_zero] using hy
  | succ m ih =>
    intro y hy
    rw [tags_succ, ← List.append_assoc]
    exact Or.inl ⟨_, ih y hy, _, tag_mem_ptr base tag (i + m), rfl⟩

theorem ptr_reverse (base : VLetter) (tag : Nat → VLetter) :
    ∀ (i : Nat) (w : Word VLetter), w ∈ ptr base tag i → w.reverse ∈ ptr base tag i := by
  intro i
  induction i with
  | zero =>
    intro w hw
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | succ i ih =>
    intro w hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩ | rfl
    · exact Or.inl ⟨_, ih v hv, _, ih u hu, by simp⟩
    · exact Or.inr rfl

theorem ptr_reverse_iff (base : VLetter) (tag : Nat → VLetter) (i : Nat) (w : Word VLetter) :
    w.reverse ∈ ptr base tag i ↔ w ∈ ptr base tag i := by
  constructor
  · intro h
    simpa using ptr_reverse base tag i _ h
  · exact ptr_reverse base tag i w

/-! The contexts of the inlined presentation. -/

def ctxF (n : Nat) : Fam → Nat → Context VLetter
  | .P, i => ([], tags p i (n - i) ++ [k₁])
  | .Q, i => ([], tags q i (n - i) ++ [k₂])
  | .R, i => (a₁ :: (tags r i (n - i)).reverse, [])
  | .R', i => (a₂ :: (tags r' i (n - i)).reverse, [])

theorem ctxF_length (n : Nat) (f : Fam) (i : Nat) :
    (ctxF n f i).1.length + (ctxF n f i).2.length = n - i + 1 := by
  cases f <;> simp [ctxF, tags_length] <;> omega

/-- Every word of `ptr_i` is accepted in the context of `F_i`. -/
theorem ctxF_easy (n : Nat) (f : Fam) (i : Nat) (hi : i ≤ n) (y : Word VLetter)
    (hy : y ∈ ptr f.base f.tag i) : (ctxF n f i).1 ++ y ++ (ctxF n f i).2 ∈ Vlang n := by
  have hn : i + (n - i) = n := by omega
  cases f with
  | P =>
    have he := ptr_extend a p i (n - i) y hy
    rw [hn] at he
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, he, by simp [ctxF]⟩)))
  | Q =>
    have he := ptr_extend a q i (n - i) y hy
    rw [hn] at he
    exact Or.inl (Or.inl (Or.inr ⟨_, he, by simp [ctxF]⟩))
  | R =>
    have he := ptr_extend b r i (n - i) y.reverse (ptr_reverse b r i y hy)
    rw [hn] at he
    have he' := ptr_reverse b r n _ he
    exact Or.inl (Or.inr ⟨_, he', by simp [ctxF]⟩)
  | R' =>
    have he := ptr_extend b r' i (n - i) y.reverse (ptr_reverse b r' i y hy)
    rw [hn] at he
    have he' := ptr_reverse b r' n _ he
    exact Or.inr ⟨_, he', by simp [ctxF]⟩

theorem ptrP_parse (i m : Nat) (y : Word VLetter) (h : y ++ tags p i m ∈ ptr a p (i + m)) :
    y ∈ ptr a p i :=
  ptr_parse a p (fun j => by simp) (fun i j h => by simpa using h) i m y h

theorem ptrQ_parse (i m : Nat) (y : Word VLetter) (h : y ++ tags q i m ∈ ptr a q (i + m)) :
    y ∈ ptr a q i :=
  ptr_parse a q (fun j => by simp) (fun i j h => by simpa using h) i m y h

theorem ptrR_parse (i m : Nat) (y : Word VLetter) (h : y ++ tags r i m ∈ ptr b r (i + m)) :
    y ∈ ptr b r i :=
  ptr_parse b r (fun j => by simp) (fun i j h => by simpa using h) i m y h

theorem ptrR'_parse (i m : Nat) (y : Word VLetter) (h : y ++ tags r' i m ∈ ptr b r' (i + m)) :
    y ∈ ptr b r' i :=
  ptr_parse b r' (fun j => by simp) (fun i j h => by simpa using h) i m y h

/-- Below the top level, the context of `F_i` accepts exactly `ptr_i`
(the inclusion needed here). -/
theorem ctxF_parse (n : Nat) (f : Fam) (i : Nat) (hi : i < n) (y : Word VLetter)
    (h : (ctxF n f i).1 ++ y ++ (ctxF n f i).2 ∈ Vlang n) : y ∈ ptr f.base f.tag i := by
  have hn : i + (n - i) = n := by omega
  have hpos : 0 < n - i := by omega
  cases f with
  | P =>
    have hm : p i ∈ [] ++ y ++ (tags p i (n - i) ++ [k₁]) :=
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (tag_mem_tags p i _ hpos))))
    change [] ++ y ++ (tags p i (n - i) ++ [k₁]) ∈ Vlang n at h
    rcases h with ((((⟨x, z, hx, hz, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) |
      ⟨u, hu, he⟩)
    · rw [he] at hm
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> simp at hm
    · have he' : (y ++ tags p i (n - i)) ++ [k₁] = u ++ [k₁] := by rw [← he]; simp
      obtain ⟨h₁, _⟩ := List.append_inj' he' rfl
      exact ptrP_parse i (n - i) y (by rw [hn, h₁]; exact hu)
    · rw [he] at hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd hm (not_mem_ptr a q n u hu _ (by simp) (fun j => by simp))
      · simp at hm
    · rw [he] at hm
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · simp at hm
      · exact absurd hm (not_mem_ptr b r n u hu _ (by simp) (fun j => by simp))
    · rw [he] at hm
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · simp at hm
      · exact absurd hm (not_mem_ptr b r' n u hu _ (by simp) (fun j => by simp))
  | Q =>
    have hm : q i ∈ [] ++ y ++ (tags q i (n - i) ++ [k₂]) :=
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (tag_mem_tags q i _ hpos))))
    change [] ++ y ++ (tags q i (n - i) ++ [k₂]) ∈ Vlang n at h
    rcases h with ((((⟨x, z, hx, hz, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) |
      ⟨u, hu, he⟩)
    · rw [he] at hm
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> simp at hm
    · rw [he] at hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd hm (not_mem_ptr a p n u hu _ (by simp) (fun j => by simp))
      · simp at hm
    · have he' : (y ++ tags q i (n - i)) ++ [k₂] = u ++ [k₂] := by rw [← he]; simp
      obtain ⟨h₁, _⟩ := List.append_inj' he' rfl
      exact ptrQ_parse i (n - i) y (by rw [hn, h₁]; exact hu)
    · rw [he] at hm
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · simp at hm
      · exact absurd hm (not_mem_ptr b r n u hu _ (by simp) (fun j => by simp))
    · rw [he] at hm
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · simp at hm
      · exact absurd hm (not_mem_ptr b r' n u hu _ (by simp) (fun j => by simp))
  | R =>
    have hm : r i ∈ (a₁ :: (tags r i (n - i)).reverse) ++ y ++ [] := by
      simp only [List.append_nil, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_reverse]
      exact Or.inr (Or.inl (tag_mem_tags r i _ hpos))
    change (a₁ :: (tags r i (n - i)).reverse) ++ y ++ [] ∈ Vlang n at h
    rcases h with ((((⟨x, z, hx, hz, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) |
      ⟨u, hu, he⟩)
    · rw [he] at hm
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> simp at hm
    · rw [he] at hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd hm (not_mem_ptr a p n u hu _ (by simp) (fun j => by simp))
      · simp at hm
    · rw [he] at hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd hm (not_mem_ptr a q n u hu _ (by simp) (fun j => by simp))
      · simp at hm
    · have he' : a₁ :: ((tags r i (n - i)).reverse ++ y) = a₁ :: u := by rw [← he]; simp
      have hu' : (tags r i (n - i)).reverse ++ y = u := (List.cons.inj he').2
      rw [← hu', ← ptr_reverse_iff] at hu
      simp only [List.reverse_append, List.reverse_reverse] at hu
      rw [← ptr_reverse_iff]
      exact ptrR_parse i (n - i) y.reverse (by rw [hn]; exact hu)
    · have hh := congrArg List.head? he
      simp at hh
  | R' =>
    have hm : r' i ∈ (a₂ :: (tags r' i (n - i)).reverse) ++ y ++ [] := by
      simp only [List.append_nil, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_reverse]
      exact Or.inr (Or.inl (tag_mem_tags r' i _ hpos))
    change (a₂ :: (tags r' i (n - i)).reverse) ++ y ++ [] ∈ Vlang n at h
    rcases h with ((((⟨x, z, hx, hz, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) |
      ⟨u, hu, he⟩)
    · rw [he] at hm
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> simp at hm
    · rw [he] at hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd hm (not_mem_ptr a p n u hu _ (by simp) (fun j => by simp))
      · simp at hm
    · rw [he] at hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd hm (not_mem_ptr a q n u hu _ (by simp) (fun j => by simp))
      · simp at hm
    · have hh := congrArg List.head? he
      simp at hh
    · have he' : a₂ :: ((tags r' i (n - i)).reverse ++ y) = a₂ :: u := by rw [← he]; simp
      have hu' : (tags r' i (n - i)).reverse ++ y = u := (List.cons.inj he').2
      rw [← hu', ← ptr_reverse_iff] at hu
      simp only [List.reverse_append, List.reverse_reverse] at hu
      rw [← ptr_reverse_iff]
      exact ptrR'_parse i (n - i) y.reverse (by rw [hn]; exact hu)

/-! The inlined grammar. -/

inductive WNT (n : Nat) where
  | S | C
  | F (f : Fam) (i : Fin (n + 1))
  deriving DecidableEq

inductive WRules (n : Nat) : WNT n → List (MixedSymbol (WNT n) VLetter) → Prop
  | sC₁ : WRules n .S [.inr a₁, .inl .C]
  | sC₂ : WRules n .S [.inr a₂, .inl .C]
  | sP : WRules n .S [.inl (.F .P (Fin.last n)), .inr k₁]
  | sQ : WRules n .S [.inl (.F .Q (Fin.last n)), .inr k₂]
  | sR : WRules n .S [.inr a₁, .inl (.F .R (Fin.last n))]
  | sR' : WRules n .S [.inr a₂, .inl (.F .R' (Fin.last n))]
  | cK₁ : WRules n .C [.inr k₁]
  | cK₂ : WRules n .C [.inr k₂]
  | ftag (f : Fam) (i : Fin (n + 1)) : WRules n (.F f i) [.inr (f.tag i)]
  | fbase (f : Fam) (i : Fin (n + 1)) (h : i.val = 0) : WRules n (.F f i) [.inr f.base]
  | fdouble (f : Fam) (i j : Fin (n + 1)) (h : i.val = j.val + 1) :
      WRules n (.F f i) [.inl (.F f j), .inl (.F f j)]

def WYield (n : Nat) : WNT n → Set (Word VLetter)
  | .S => Vlang n
  | .C => {[k₁], [k₂]}
  | .F f i => ptr f.base f.tag i.val

theorem WYield_closed (n : Nat) : GrammarClosed (WRules n) (WYield n) := by
  intro B w hw
  obtain ⟨rhs, hr, hd⟩ := hw
  cases hr with
  | sC₁ =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    rcases hx with rfl | rfl <;>
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, by simp, by simp, rfl⟩)))
  | sC₂ =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    rcases hx with rfl | rfl <;>
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, by simp, by simp, rfl⟩)))
  | sP =>
    obtain ⟨x, y, rfl, hx, y', rfl, rfl⟩ := hd
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
  | sQ =>
    obtain ⟨x, y, rfl, hx, y', rfl, rfl⟩ := hd
    exact Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
  | sR =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    exact Or.inl (Or.inr ⟨x, hx, by simp⟩)
  | sR' =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    exact Or.inr ⟨x, hx, by simp⟩
  | cK₁ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact Or.inl rfl
  | cK₂ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact Or.inr rfl
  | ftag f i =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact tag_mem_ptr f.base f.tag i.val
  | fbase f i h =>
    obtain ⟨y, rfl, rfl⟩ := hd
    change [f.base] ∈ ptr f.base f.tag i.val
    rw [h]
    exact Or.inl rfl
  | fdouble f i j h =>
    obtain ⟨x, y, rfl, hx, y₁, y₂, rfl, hy, rfl⟩ := hd
    change x ++ (y₁ ++ []) ∈ ptr f.base f.tag i.val
    rw [h]
    exact Or.inl ⟨x, hx, y₁, hy, by simp⟩

theorem ptr_mem_leastW (n : Nat) (f : Fam) :
    ∀ (i : Nat) (hi : i < n + 1), ptr f.base f.tag i ⊆ LeastClosedLanguage (WRules n) (.F f ⟨i, hi⟩) := by
  intro i
  induction i with
  | zero =>
    intro hi w hw
    rcases hw with rfl | rfl
    · exact leastClosed_closed (WRules n) _ ⟨_, WRules.fbase f ⟨0, hi⟩ rfl, ⟨[], rfl, rfl⟩⟩
    · exact leastClosed_closed (WRules n) _ ⟨_, WRules.ftag f ⟨0, hi⟩, ⟨[], rfl, rfl⟩⟩
  | succ j ih =>
    intro hi w hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩ | rfl
    · have hj : j < n + 1 := by omega
      exact leastClosed_closed (WRules n) _ ⟨_, WRules.fdouble f ⟨j + 1, hi⟩ ⟨j, hj⟩ rfl,
        ⟨u, v, rfl, ih hj hu, v, [], by simp, ih hj hv, rfl⟩⟩
    · exact leastClosed_closed (WRules n) _ ⟨_, WRules.ftag f ⟨j + 1, hi⟩, ⟨[], rfl, rfl⟩⟩

theorem WRules_least (n : Nat) (B : WNT n) :
    LeastClosedLanguage (WRules n) B = WYield n B := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (WYield_closed n) B
  · have hC : ∀ c, (c = k₁ ∨ c = k₂) → [c] ∈ LeastClosedLanguage (WRules n) .C := by
      rintro c (rfl | rfl)
      · exact leastClosed_closed _ _ ⟨_, WRules.cK₁, ⟨[], rfl, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, WRules.cK₂, ⟨[], rfl, rfl⟩⟩
    have hlast : ∀ f, ptr f.base f.tag n ⊆
        LeastClosedLanguage (WRules n) (.F f (Fin.last n)) :=
      fun f => ptr_mem_leastW n f n (by omega)
    cases B with
    | S =>
      intro w hw
      rcases hw with ((((⟨x, y, hx, hy, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) |
        ⟨u, hu, rfl⟩)
      · rcases hx with rfl | rfl
        · exact leastClosed_closed _ _ ⟨_, WRules.sC₁,
            ⟨[y], rfl, [y], [], by simp, hC y hy, rfl⟩⟩
        · exact leastClosed_closed _ _ ⟨_, WRules.sC₂,
            ⟨[y], rfl, [y], [], by simp, hC y hy, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, WRules.sP,
          ⟨u, [k₁], rfl, hlast .P hu, [], rfl, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, WRules.sQ,
          ⟨u, [k₂], rfl, hlast .Q hu, [], rfl, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, WRules.sR,
          ⟨u, rfl, u, [], by simp, hlast .R hu, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, WRules.sR',
          ⟨u, rfl, u, [], by simp, hlast .R' hu, rfl⟩⟩
    | C =>
      rintro w (rfl | rfl)
      · exact hC _ (Or.inl rfl)
      · exact hC _ (Or.inr rfl)
    | F f i => exact ptr_mem_leastW n f i.val i.isLt

theorem WRules_language (n : Nat) : grammarLanguage (WRules n) {WNT.S} = Vlang n := by
  ext w
  constructor
  · rintro ⟨B, hB, hw⟩
    have he : B = WNT.S := hB
    subst he
    rw [WRules_least] at hw
    exact hw
  · intro hw
    exact ⟨WNT.S, rfl, by rw [WRules_least]; exact hw⟩

def WCtx (n : Nat) : WNT n → Set (Context VLetter)
  | .S => {([], [])}
  | .C => {([a₁], []), ([a₂], [])}
  | .F f i => {ctxF n f i.val}

theorem mem_exemplars_single (L : Set (Word VLetter)) (c : Context VLetter) (w : Word VLetter) :
    w ∈ exemplars L {c} ↔ c.1 ++ w ++ c.2 ∈ L := by
  constructor
  · intro h
    exact h c rfl
  · intro h d hd
    have he : d = c := hd
    subst he
    exact h

theorem W_context_closed (n : Nat) :
    GrammarClosed (WRules n) (fun B => exemplars (Vlang n) (WCtx n B)) := by
  intro B w hw
  obtain ⟨rhs, hr, hd⟩ := hw
  have hS : ∀ w, w ∈ Vlang n → w ∈ exemplars (Vlang n) (WCtx n .S) := by
    intro w hw
    exact (mem_exemplars_single _ _ _).mpr (by simpa using hw)
  cases hr with
  | sC₁ =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    apply hS
    simpa using hx ([a₁], []) (Or.inl rfl)
  | sC₂ =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    apply hS
    simpa using hx ([a₂], []) (Or.inr rfl)
  | sP =>
    obtain ⟨x, y, rfl, hx, y', rfl, rfl⟩ := hd
    apply hS
    have h := (mem_exemplars_single _ _ _).mp hx
    simpa [ctxF, tags_zero] using h
  | sQ =>
    obtain ⟨x, y, rfl, hx, y', rfl, rfl⟩ := hd
    apply hS
    have h := (mem_exemplars_single _ _ _).mp hx
    simpa [ctxF, tags_zero] using h
  | sR =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    apply hS
    have h := (mem_exemplars_single _ _ _).mp hx
    simpa [ctxF, tags_zero] using h
  | sR' =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    apply hS
    have h := (mem_exemplars_single _ _ _).mp hx
    simpa [ctxF, tags_zero] using h
  | cK₁ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    rintro c (rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, Or.inl rfl, Or.inl rfl, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, Or.inr rfl, Or.inl rfl, rfl⟩)))
  | cK₂ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    rintro c (rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, Or.inl rfl, Or.inr rfl, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, Or.inr rfl, Or.inr rfl, rfl⟩)))
  | ftag f i =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact (mem_exemplars_single _ _ _).mpr
      (ctxF_easy n f i.val (Nat.lt_succ_iff.mp i.isLt) _ (tag_mem_ptr f.base f.tag i.val))
  | fbase f i h =>
    obtain ⟨y, rfl, rfl⟩ := hd
    apply (mem_exemplars_single _ _ _).mpr
    apply ctxF_easy n f i.val (Nat.lt_succ_iff.mp i.isLt)
    rw [h]
    exact Or.inl rfl
  | fdouble f i j h =>
    obtain ⟨x, y, rfl, hx, y₁, y₂, rfl, hy, rfl⟩ := hd
    have hj : j.val < n := by have := i.isLt; omega
    have hx' := ctxF_parse n f j.val hj x ((mem_exemplars_single _ _ _).mp hx)
    have hy' := ctxF_parse n f j.val hj y₁ ((mem_exemplars_single _ _ _).mp hy)
    apply (mem_exemplars_single _ _ _).mpr
    apply ctxF_easy n f i.val (Nat.lt_succ_iff.mp i.isLt)
    rw [h]
    exact Or.inl ⟨x, hx', y₁, hy', by simp⟩

/-- Proposition 4.8(c): the inlined grammar generates `V_n` and has a
context presentation with contexts of length at most `n+1`; the context
of `𝒫_0` has length exactly `n+1`. -/
theorem nonprincipal_inlined_presentation (n : Nat) :
    grammarLanguage (WRules n) {WNT.S} = Vlang n ∧
    SoundPrefixedPoint (WRules n) {WNT.S}
      (fun B => exemplars (grammarLanguage (WRules n) {WNT.S}) (WCtx n B)) ∧
    (∀ B, ∀ c ∈ WCtx n B, c.1.length + c.2.length ≤ n + 1) ∧
    (ctxF n .P 0).1.length + (ctxF n .P 0).2.length = n + 1 ∧
    (∀ B rhs, WRules n B rhs → rhs.length ≤ 2) := by
  refine ⟨WRules_language n, ?_, ?_, ?_, ?_⟩
  · rw [WRules_language]
    apply (spp_iff _ _ _).mpr
    refine ⟨W_context_closed n, ?_⟩
    intro B hB w hw
    have he : B = WNT.S := hB
    subst he
    rw [WRules_language]
    simpa using (mem_exemplars_single _ _ _).mp hw
  · intro B c hc
    cases B with
    | S =>
      have he : c = ([], []) := hc
      subst he
      simp
    | C =>
      rcases hc with rfl | rfl <;> simp
    | F f i =>
      have he : c = ctxF n f i.val := hc
      subst he
      rw [ctxF_length]
      omega
  · rw [ctxF_length]
    omega
  · intro B rhs hr
    cases hr <;> simp

end KuriyamaMathlib.NonPrincipal
