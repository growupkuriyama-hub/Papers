import KuriyamaMathlib.Paper09.NonPrincipalFamily
import KuriyamaMathlib.CFG.LeastSemantics

/-! Paper 09 prop:nonprincipal (a) (Proposition 4.8(a), IJFCS numbering).

The grammar `G^V_n`: `S → A C | 𝒫_n k₁ | 𝒬_n k₂ | a₁ ℛ_n | a₂ ℛ'_n`,
`A → a₁ | a₂`, `C → k₁ | k₂`, and for each of the four pointer families
`F_i → F_{i-1} F_{i-1} | tag_i` (`1 ≤ i ≤ n`), `F_0 → base | tag_0`.
It generates `V_n` and has the SPP with kernels `K_S = {a₁k₁}`,
`K_A = {a₁,a₂}`, `K_C = {k₁,k₂}`, `K_{F_i} = {tag_i}`. -/
namespace KuriyamaMathlib.NonPrincipal
open LeanCfgProject.TCS1
open VLetter

inductive Fam where
  | P | Q | R | R'
  deriving DecidableEq, Repr

def Fam.base : Fam → VLetter
  | .P => a | .Q => a | .R => b | .R' => b

def Fam.tag : Fam → Nat → VLetter
  | .P => p | .Q => q | .R => r | .R' => r'

inductive VNT (n : Nat) where
  | S | A | C
  | F (f : Fam) (i : Fin (n + 1))
  deriving DecidableEq

inductive VRules (n : Nat) : VNT n → List (MixedSymbol (VNT n) VLetter) → Prop
  | sAC : VRules n .S [.inl .A, .inl .C]
  | sP : VRules n .S [.inl (.F .P (Fin.last n)), .inr k₁]
  | sQ : VRules n .S [.inl (.F .Q (Fin.last n)), .inr k₂]
  | sR : VRules n .S [.inr a₁, .inl (.F .R (Fin.last n))]
  | sR' : VRules n .S [.inr a₂, .inl (.F .R' (Fin.last n))]
  | aA₁ : VRules n .A [.inr a₁]
  | aA₂ : VRules n .A [.inr a₂]
  | cK₁ : VRules n .C [.inr k₁]
  | cK₂ : VRules n .C [.inr k₂]
  | ftag (f : Fam) (i : Fin (n + 1)) : VRules n (.F f i) [.inr (f.tag i)]
  | fbase (f : Fam) (i : Fin (n + 1)) (h : i.val = 0) : VRules n (.F f i) [.inr f.base]
  | fdouble (f : Fam) (i j : Fin (n + 1)) (h : i.val = j.val + 1) :
      VRules n (.F f i) [.inl (.F f j), .inl (.F f j)]

theorem tag_mem_ptr (base : VLetter) (tag : Nat → VLetter) (i : Nat) :
    [tag i] ∈ ptr base tag i := by
  cases i with
  | zero => exact Or.inr rfl
  | succ j => exact Or.inr rfl

theorem fam_tag_ne_base (f : Fam) (j : Nat) : f.tag j ≠ f.base := by
  cases f <;> simp [Fam.tag, Fam.base]

theorem fam_tag_inj (f : Fam) (i j : Nat) (h : f.tag i = f.tag j) : i = j := by
  cases f <;> simpa [Fam.tag] using h

/-- Replacing one occurrence of `tag i` in a pointer word by any word of
`ptr i` gives a pointer word. -/
theorem ptr_replace (base : VLetter) (tag : Nat → VLetter)
    (htag : ∀ j, tag j ≠ base) (hinj : ∀ i j, tag i = tag j → i = j) :
    ∀ (i' : Nat) (l s : Word VLetter) (i : Nat), l ++ [tag i] ++ s ∈ ptr base tag i' →
      ∀ y ∈ ptr base tag i, l ++ y ++ s ∈ ptr base tag i' := by
  intro i'
  induction i' with
  | zero =>
    intro l s i hw y hy
    rcases hw with h | h
    · have hm := mem_of_split h
      simp only [List.mem_singleton] at hm
      exact absurd hm (htag i)
    · have hl := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hl
      obtain rfl : l = [] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : s = [] := List.length_eq_zero_iff.mp (by omega)
      have he : tag i = tag 0 := by simpa using h
      obtain rfl := hinj i 0 he
      simpa using hy
  | succ i' ih =>
    intro l s i hw y hy
    rcases hw with ⟨u, hu, v, hv, he⟩ | h
    · have he' : l ++ (tag i :: s) = u ++ v := by simpa using he
      rcases List.append_eq_append_iff.mp he' with ⟨as, hu', hs⟩ | ⟨bs, hl', hv'⟩
      · cases as with
        | nil =>
          simp only [List.append_nil] at hu'
          simp only [List.nil_append] at hs
          rw [hu'] at hu
          have h₁ := ih [] s i (by simpa [← hs] using hv) y hy
          exact Or.inl ⟨l, hu, y ++ s, by simpa using h₁, by simp⟩
        | cons t as' =>
          simp only [List.cons_append, List.cons.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have h₁ := ih l as' i (by rw [hu'] at hu; simpa using hu) y hy
          exact Or.inl ⟨l ++ y ++ as', h₁, v, hv, by simp⟩
      · have h₁ := ih bs s i (by rw [hv'] at hv; simpa using hv) y hy
        exact Or.inl ⟨u, hu, bs ++ y ++ s, h₁, by rw [hl']; simp⟩
    · have hl := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hl
      obtain rfl : l = [] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : s = [] := List.length_eq_zero_iff.mp (by omega)
      have he : tag i = tag (i' + 1) := by simpa using h
      obtain rfl := hinj i (i' + 1) he
      simpa using hy

theorem ptrF_replace (f : Fam) (i' : Nat) (l s : Word VLetter) (i : Nat)
    (hw : l ++ [f.tag i] ++ s ∈ ptr f.base f.tag i') (y : Word VLetter)
    (hy : y ∈ ptr f.base f.tag i) : l ++ y ++ s ∈ ptr f.base f.tag i' :=
  ptr_replace f.base f.tag (fam_tag_ne_base f) (fam_tag_inj f) i' l s i hw y hy

theorem not_mem_ptrF (f : Fam) (i : Nat) (w : Word VLetter) (hw : w ∈ ptr f.base f.tag i)
    (c : VLetter) (hb : c ≠ f.base) (ht : ∀ j, c ≠ f.tag j) : c ∉ w :=
  not_mem_ptr f.base f.tag i w hw c hb ht

/-- Last-letter split: `l ++ [c] ++ s = u ++ [d]` with `c ≠ d`. -/
theorem split_last {l s u : Word VLetter} {c d : VLetter} (hcd : c ≠ d)
    (h : l ++ [c] ++ s = u ++ [d]) : ∃ s', s = s' ++ [d] ∧ l ++ [c] ++ s' = u := by
  rcases List.eq_nil_or_concat s with rfl | ⟨s', e, rfl⟩
  · have h0 : l ++ [c] = u ++ [d] := by rw [← h]; simp
    obtain ⟨_, h2⟩ := List.append_inj' h0 rfl
    simp only [List.cons.injEq, and_true] at h2
    exact absurd h2 hcd
  · have h' : (l ++ [c] ++ s') ++ [e] = u ++ [d] := by rw [← h]; simp
    obtain ⟨h₁, h₂⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at h₂
    subst h₂
    exact ⟨s', by simp, h₁⟩

/-- Occurrences of a pointer letter in `V_n` can be replaced by any word
of the matching pointer language. -/
theorem V_replace (n : Nat) (f : Fam) (l s : Word VLetter) (i : Nat)
    (hw : l ++ [f.tag i] ++ s ∈ Vlang n) (y : Word VLetter)
    (hy : y ∈ ptr f.base f.tag i) : l ++ y ++ s ∈ Vlang n := by
  have hmem := fun {W : Word VLetter} (h : l ++ [f.tag i] ++ s = W) => mem_of_split h
  rcases hw with ((((⟨x, z, hx, hz, he⟩ | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩) | ⟨u, hu, he⟩)
  · have hm := hmem he
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> cases f <;> simp [Fam.tag] at hm
  · cases f with
    | P =>
      obtain ⟨s', rfl, hu'⟩ := split_last (by simp [Fam.tag]) he
      have h₁ := ptrF_replace .P n l s' i (by rw [hu']; exact hu) y hy
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, h₁, by simp⟩)))
    | _ =>
      have hm := hmem he
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd hm (not_mem_ptr a p n u hu _ (by simp [Fam.tag]) (fun j => by simp [Fam.tag]))
      · simp [Fam.tag] at hm
  · cases f with
    | Q =>
      obtain ⟨s', rfl, hu'⟩ := split_last (by simp [Fam.tag]) he
      have h₁ := ptrF_replace .Q n l s' i (by rw [hu']; exact hu) y hy
      exact Or.inl (Or.inl (Or.inr ⟨_, h₁, by simp⟩))
    | _ =>
      have hm := hmem he
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact absurd hm (not_mem_ptr a q n u hu _ (by simp [Fam.tag]) (fun j => by simp [Fam.tag]))
      · simp [Fam.tag] at hm
  · cases f with
    | R =>
      cases l with
      | nil => simp [Fam.tag] at he
      | cons t l' =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he'⟩ := he
        have h₁ := ptrF_replace .R n l' s i (by rw [he']; exact hu) y hy
        exact Or.inl (Or.inr ⟨_, h₁, by simp⟩)
    | _ =>
      have hm := hmem he
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · simp [Fam.tag] at hm
      · exact absurd hm (not_mem_ptr b r n u hu _ (by simp [Fam.tag]) (fun j => by simp [Fam.tag]))
  · cases f with
    | R' =>
      cases l with
      | nil => simp [Fam.tag] at he
      | cons t l' =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he'⟩ := he
        have h₁ := ptrF_replace .R' n l' s i (by rw [he']; exact hu) y hy
        exact Or.inr ⟨_, h₁, by simp⟩
    | _ =>
      have hm := hmem he
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · simp [Fam.tag] at hm
      · exact absurd hm (not_mem_ptr b r' n u hu _ (by simp [Fam.tag]) (fun j => by simp [Fam.tag]))

/-! The language of `G^V_n`. -/

def VYield (n : Nat) : VNT n → Set (Word VLetter)
  | .S => Vlang n
  | .A => {[a₁], [a₂]}
  | .C => {[k₁], [k₂]}
  | .F f i => ptr f.base f.tag i.val

theorem VYield_closed (n : Nat) : GrammarClosed (VRules n) (VYield n) := by
  intro B w hw
  obtain ⟨rhs, hr, hd⟩ := hw
  cases hr with
  | sAC =>
    obtain ⟨x, y, rfl, hx, y₁, y₂, rfl, hy, rfl⟩ := hd
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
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
  | aA₁ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact Or.inl rfl
  | aA₂ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact Or.inr rfl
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

theorem ptr_mem_least (n : Nat) (f : Fam) :
    ∀ (i : Nat) (hi : i < n + 1), ptr f.base f.tag i ⊆ LeastClosedLanguage (VRules n) (.F f ⟨i, hi⟩) := by
  intro i
  induction i with
  | zero =>
    intro hi w hw
    rcases hw with rfl | rfl
    · exact leastClosed_closed (VRules n) _ ⟨_, VRules.fbase f ⟨0, hi⟩ rfl, ⟨[], rfl, rfl⟩⟩
    · exact leastClosed_closed (VRules n) _ ⟨_, VRules.ftag f ⟨0, hi⟩, ⟨[], rfl, rfl⟩⟩
  | succ j ih =>
    intro hi w hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩ | rfl
    · have hj : j < n + 1 := by omega
      exact leastClosed_closed (VRules n) _ ⟨_, VRules.fdouble f ⟨j + 1, hi⟩ ⟨j, hj⟩ rfl,
        ⟨u, v, rfl, ih hj hu, v, [], by simp, ih hj hv, rfl⟩⟩
    · exact leastClosed_closed (VRules n) _ ⟨_, VRules.ftag f ⟨j + 1, hi⟩, ⟨[], rfl, rfl⟩⟩

theorem VRules_least (n : Nat) (B : VNT n) :
    LeastClosedLanguage (VRules n) B = VYield n B := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (VYield_closed n) B
  · have hA : ∀ c, (c = a₁ ∨ c = a₂) → [c] ∈ LeastClosedLanguage (VRules n) .A := by
      rintro c (rfl | rfl)
      · exact leastClosed_closed _ _ ⟨_, VRules.aA₁, ⟨[], rfl, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, VRules.aA₂, ⟨[], rfl, rfl⟩⟩
    have hC : ∀ c, (c = k₁ ∨ c = k₂) → [c] ∈ LeastClosedLanguage (VRules n) .C := by
      rintro c (rfl | rfl)
      · exact leastClosed_closed _ _ ⟨_, VRules.cK₁, ⟨[], rfl, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, VRules.cK₂, ⟨[], rfl, rfl⟩⟩
    have hlast : ∀ f, ptr f.base f.tag n ⊆
        LeastClosedLanguage (VRules n) (.F f (Fin.last n)) :=
      fun f => ptr_mem_least n f n (by omega)
    cases B with
    | S =>
      intro w hw
      rcases hw with ((((⟨x, y, hx, hy, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) |
        ⟨u, hu, rfl⟩)
      · exact leastClosed_closed _ _ ⟨_, VRules.sAC,
          ⟨[x], [y], rfl, hA x hx, [y], [], by simp, hC y hy, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, VRules.sP,
          ⟨u, [k₁], rfl, hlast .P hu, [], rfl, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, VRules.sQ,
          ⟨u, [k₂], rfl, hlast .Q hu, [], rfl, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, VRules.sR,
          ⟨u, rfl, u, [], by simp, hlast .R hu, rfl⟩⟩
      · exact leastClosed_closed _ _ ⟨_, VRules.sR',
          ⟨u, rfl, u, [], by simp, hlast .R' hu, rfl⟩⟩
    | A =>
      rintro w (rfl | rfl)
      · exact hA _ (Or.inl rfl)
      · exact hA _ (Or.inr rfl)
    | C =>
      rintro w (rfl | rfl)
      · exact hC _ (Or.inl rfl)
      · exact hC _ (Or.inr rfl)
    | F f i => exact ptr_mem_least n f i.val i.isLt

theorem VRules_language (n : Nat) : grammarLanguage (VRules n) {VNT.S} = Vlang n := by
  ext w
  constructor
  · rintro ⟨B, hB, hw⟩
    have he : B = VNT.S := hB
    subst he
    rw [VRules_least] at hw
    exact hw
  · intro hw
    exact ⟨VNT.S, rfl, by rw [VRules_least]; exact hw⟩

/-! The kernel SPP of Proposition 4.8(a). -/

def VKernel (n : Nat) : VNT n → Set (Word VLetter)
  | .S => {[a₁, k₁]}
  | .A => {[a₁], [a₂]}
  | .C => {[k₁], [k₂]}
  | .F f i => {[f.tag i.val]}

theorem frames_a₁k₁ (n : Nat) (c : Context VLetter)
    (hc : c.1 ++ [a₁, k₁] ++ c.2 ∈ Vlang n) : c.1 = [] ∧ c.2 = [] := by
  obtain ⟨h₁, h₂⟩ := ctx_a₁ n c.1 (k₁ :: c.2) (by simpa using hc)
  refine ⟨h₁, ?_⟩
  rcases h₂ with h | h | h
  · simpa using h
  · simp at h
  · exact absurd h (fun hm => not_mem_ptr b r n _ hm k₁ (by decide) (fun j => by simp)
      (by simp))

theorem closure_a₁k₁_of_mem (n : Nat) (w : Word VLetter) (hw : w ∈ Vlang n) :
    w ∈ closure (Vlang n) {[a₁, k₁]} := by
  intro c hc
  have h := hc [a₁, k₁] rfl
  obtain ⟨h₁, h₂⟩ := frames_a₁k₁ n c h
  rw [h₁, h₂]
  simpa using hw

theorem ptr_subset_closure (n : Nat) (f : Fam) (i : Nat) :
    ptr f.base f.tag i ⊆ closure (Vlang n) {[f.tag i]} := by
  intro y hy c hc
  have h := hc [f.tag i] rfl
  exact V_replace n f c.1 c.2 i h y hy

theorem closure_double (n : Nat) (f : Fam) (j : Nat) (x y : Word VLetter)
    (hx : x ∈ closure (Vlang n) {[f.tag j]}) (hy : y ∈ closure (Vlang n) {[f.tag j]}) :
    x ++ y ∈ closure (Vlang n) {[f.tag (j + 1)]} := by
  intro c hc
  have h := hc [f.tag (j + 1)] rfl
  have hdd : [f.tag j] ++ [f.tag j] ∈ ptr f.base f.tag (j + 1) :=
    Or.inl ⟨_, tag_mem_ptr _ _ j, _, tag_mem_ptr _ _ j, rfl⟩
  have h₁ := V_replace n f c.1 c.2 (j + 1) h _ hdd
  have h₂ : c.1 ++ x ++ ([f.tag j] ++ c.2) ∈ Vlang n := by
    apply hx (c.1, [f.tag j] ++ c.2)
    intro e he
    have hee : e = [f.tag j] := he
    subst hee
    simpa only [List.append_assoc] using h₁
  have h₃ := hy (c.1 ++ x, c.2) (by
    intro e he
    have hee : e = [f.tag j] := he
    subst hee
    simpa only [List.append_assoc] using h₂)
  simpa only [List.append_assoc] using h₃

theorem V_kernel_closed (n : Nat) :
    GrammarClosed (VRules n) (fun B => closure (Vlang n) (VKernel n B)) := by
  intro B w hw
  obtain ⟨rhs, hr, hd⟩ := hw
  cases hr with
  | sAC =>
    obtain ⟨x, y, rfl, hx, y₁, y₂, rfl, hy, rfl⟩ := hd
    apply closure_a₁k₁_of_mem
    have hk : ∀ k, (k = k₁ ∨ k = k₂) → x ++ [k] ∈ Vlang n := by
      intro k hk
      have h := hx ([], [k]) (by
        rintro e (rfl | rfl) <;> rcases hk with rfl | rfl <;>
          exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, by simp, by simp, rfl⟩))))
      simpa using h
    have h := hy (x, []) (by
      rintro e (rfl | rfl)
      · simpa using hk k₁ (Or.inl rfl)
      · simpa using hk k₂ (Or.inr rfl))
    simpa using h
  | sP =>
    obtain ⟨x, y, rfl, hx, y', rfl, rfl⟩ := hd
    apply closure_a₁k₁_of_mem
    have h := hx ([], [k₁]) (by
      rintro e rfl
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, tag_mem_ptr a p n, by simp [Fam.tag]⟩))))
    simpa using h
  | sQ =>
    obtain ⟨x, y, rfl, hx, y', rfl, rfl⟩ := hd
    apply closure_a₁k₁_of_mem
    have h := hx ([], [k₂]) (by
      rintro e rfl
      exact Or.inl (Or.inl (Or.inr ⟨_, tag_mem_ptr a q n, by simp [Fam.tag]⟩)))
    simpa using h
  | sR =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    apply closure_a₁k₁_of_mem
    have h := hx ([a₁], []) (by
      rintro e rfl
      exact Or.inl (Or.inr ⟨_, tag_mem_ptr b r n, by simp [Fam.tag]⟩))
    simpa using h
  | sR' =>
    obtain ⟨y, rfl, x, z, rfl, hx, rfl⟩ := hd
    apply closure_a₁k₁_of_mem
    have h := hx ([a₂], []) (by
      rintro e rfl
      exact Or.inr ⟨_, tag_mem_ptr b r' n, by simp [Fam.tag]⟩)
    simpa using h
  | aA₁ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact subset_closure _ _ (Or.inl rfl)
  | aA₂ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact subset_closure _ _ (Or.inr rfl)
  | cK₁ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact subset_closure _ _ (Or.inl rfl)
  | cK₂ =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact subset_closure _ _ (Or.inr rfl)
  | ftag f i =>
    obtain ⟨y, rfl, rfl⟩ := hd
    exact subset_closure _ _ rfl
  | fbase f i h =>
    obtain ⟨y, rfl, rfl⟩ := hd
    change [f.base] ∈ closure (Vlang n) {[f.tag i.val]}
    rw [h]
    exact ptr_subset_closure n f 0 (Or.inl rfl)
  | fdouble f i j h =>
    obtain ⟨x, y, rfl, hx, y₁, y₂, rfl, hy, rfl⟩ := hd
    change x ++ (y₁ ++ []) ∈ closure (Vlang n) {[f.tag i.val]}
    rw [h, List.append_nil]
    exact closure_double n f j.val x y₁ hx hy

/-- Proposition 4.8(a): `G^V_n` generates `V_n` and has the kernel SPP
with `K_S = {a₁k₁}`, `K_A = {a₁,a₂}`, `K_C = {k₁,k₂}`, `K_{F_i} = {tag_i}`. -/
theorem nonprincipal_kernel_spp (n : Nat) :
    grammarLanguage (VRules n) {VNT.S} = Vlang n ∧
    SoundPrefixedPoint (VRules n) {VNT.S}
      (fun B => closure (grammarLanguage (VRules n) {VNT.S}) (VKernel n B)) := by
  refine ⟨VRules_language n, ?_⟩
  rw [VRules_language]
  apply (spp_iff _ _ _).mpr
  refine ⟨V_kernel_closed n, ?_⟩
  intro B hB w hw
  have he : B = VNT.S := hB
  subst he
  rw [VRules_language]
  have h := hw ([], []) (by
    intro e he
    have hee : e = [a₁, k₁] := he
    subst hee
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, Or.inl rfl, Or.inl rfl, rfl⟩))))
  simpa using h

/-- The rule bound `ρ = 2` and kernel bound `κ = 2` of Proposition 4.8(a). -/
theorem nonprincipal_parameters (n : Nat) :
    (∀ B rhs, VRules n B rhs → rhs.length ≤ 2) ∧ (∀ B w, w ∈ VKernel n B → w.length ≤ 2) := by
  constructor
  · intro B rhs hr
    cases hr <;> simp
  · intro B w hw
    cases B with
    | S =>
      have he : w = [a₁, k₁] := hw
      simp [he]
    | A => rcases hw with rfl | rfl <;> simp
    | C => rcases hw with rfl | rfl <;> simp
    | F f i =>
      have he : w = [f.tag i.val] := hw
      simp [he]

/-- Proposition 4.8(b) for `G^V_n` itself. -/
theorem nonprincipal_same_grammar_frames (n : Nat) (Ctx : VNT n → Set (Context VLetter))
    (hX : SoundPrefixedPoint (VRules n) {VNT.S}
      (fun B => exemplars (grammarLanguage (VRules n) {VNT.S}) (Ctx B))) :
    ∃ B, (B = VNT.A ∨ B = VNT.C) ∧ ∃ c ∈ Ctx B, 2 ^ n ≤ c.1.length + c.2.length :=
  nonprincipal_context_lower_bound (VRules n) {VNT.S} .S .A .C n (VRules_language n) rfl
    VRules.sAC VRules.aA₁ VRules.aA₂ VRules.cK₁ VRules.cK₂ Ctx hX

end KuriyamaMathlib.NonPrincipal
