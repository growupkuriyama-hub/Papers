import KuriyamaMathlib.Paper09.FlatDeletion
import KuriyamaMathlib.Paper09.FrameCollision
import KuriyamaMathlib.Paper09.FrameTotalSquared

/-! Paper 09 ex:flat (iii) (Example 6.8(iii), IJFCS numbering).

Without an observer, or under a multiplicative observer with
`ŝ(a) = ŝ(b)`, every context presentation of `M♭_n` satisfies
`(ℓ+1) Σ|α| ≥ 2^n` and has total length at least `2^{n/2+1}`
(integer form `4·2^n ≤ total²`).  The witnesses are
`z_i = a^i b a^{2^n-1-i}`; at the lowest node containing this `b`, `b` is a
terminal of the production.  The code of `z_i` is the production, the
position of `b` in it and the length of the right outer context. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

/-! A production with a designated terminal. -/

def TerminalRule (R : MixedRules N α) (I : Set N) (P Q : Word α) (c : α) : Prop :=
  ∃ (A : N) (p q l r : Word α) (pre post : List (MixedSymbol N α)),
    ReachingContext R I A p q ∧ R A (pre ++ Sum.inr c :: post) ∧
    RhsRealizes (LeastClosedLanguage R) pre l ∧
    RhsRealizes (LeastClosedLanguage R) post r ∧
    P = p ++ l ∧ Q = r ++ q

structure TerminalWitness (R : MixedRules N α) (I : Set N) (P Q : Word α) (c : α) where
  A : N
  p : Word α
  q : Word α
  l : Word α
  r : Word α
  pre : List (MixedSymbol N α)
  post : List (MixedSymbol N α)
  reach : ReachingContext R I A p q
  rule : R A (pre ++ Sum.inr c :: post)
  leftYield : RhsRealizes (LeastClosedLanguage R) pre l
  rightYield : RhsRealizes (LeastClosedLanguage R) post r
  prefixEq : P = p ++ l
  suffixEq : Q = r ++ q

theorem TerminalRule.nonempty_witness {R : MixedRules N α} {I : Set N} {P Q : Word α} {c : α}
    (h : TerminalRule R I P Q c) : Nonempty (TerminalWitness R I P Q c) := by
  obtain ⟨A, p, q, l, r, pre, post, hr, hrule, hl, hy, hP, hQ⟩ := h
  exact ⟨⟨A, p, q, l, r, pre, post, hr, hrule, hl, hy, hP, hQ⟩⟩

theorem terminalRule_of_cost (R : MixedRules N α) (I : Set N) (P Q : Word α) (c : α) :
    ∀ (fuel : Nat) (A : N) (p q l r : Word α) (k : Nat),
      k < fuel → ReachingContext R I A p q →
      P = p ++ l → Q = r ++ q → NodeCost R A (l ++ [c] ++ r) k →
      TerminalRule R I P Q c := by
  intro fuel
  induction fuel with
  | zero => intro A p q l r k hk; omega
  | succ fuel ih =>
    intro A p q l r k hk hreach hP hQ hd
    obtain ⟨rhs, hrule, dd⟩ := hd
    have hj : l.length < (l ++ [c] ++ r).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    obtain ⟨pre, s, post, l₀, x, r₀, nL, nX, nR, hrhs, hw, hcost, hle, hlt, dl, dx, dr⟩ :=
      costDerives_locate R dd l.length hj
    have hw' : l ++ ([c] ++ r) = l₀ ++ x ++ r₀ := by
      simpa only [List.append_assoc] using hw
    obtain ⟨a, b, ha, hx, hb, hbne⟩ := cut_append_middle hw' hle hlt
    obtain ⟨b', rfl, hr⟩ : ∃ b', b = c :: b' ∧ r = b' ++ r₀ := by
      cases b with
      | nil => exact absurd rfl hbne
      | cons d b' =>
        obtain ⟨h₁, h₂⟩ := List.cons.inj hb
        exact ⟨b', by rw [h₁], h₂⟩
    have hrule' : R A (pre ++ s :: post) := hrhs ▸ hrule
    cases s with
    | inr letter =>
      obtain ⟨he, _⟩ := costDerives_one_terminal R letter x nX dx
      have hl := congrArg List.length (hx.symm.trans he)
      simp only [List.length_append, List.length_cons, List.length_singleton] at hl
      have ha0 : a = [] := List.length_eq_zero_iff.mp (by omega)
      have hb0 : b' = [] := List.length_eq_zero_iff.mp (by omega)
      subst ha0
      subst hb0
      have hlc : letter = c := by
        have h2 := hx.symm.trans he
        simp only [List.nil_append, List.cons.injEq, and_true] at h2
        exact h2.symm
      subst hlc
      refine ⟨A, p, q, l₀, r₀, pre, post, hreach, hrule',
        costDerives_realizes R _ (leastClosed_closed R) dl,
        costDerives_realizes R _ (leastClosed_closed R) dr, ?_, ?_⟩
      · rw [hP, ha, List.append_nil]
      · rw [hQ, hr, List.nil_append]
    | inl B =>
      obtain ⟨k', hChild, hk'⟩ := costDerives_one_nonterminal R B x nX dx
      have hd' : NodeCost R B (a ++ [c] ++ b') k' := by
        simpa only [hx, List.append_assoc, List.singleton_append] using hChild
      have hreach' := ReachingContext.child A B p q l₀ r₀ pre post hreach hrule'
        (costDerives_realizes R _ (leastClosed_closed R) dl)
        (costDerives_realizes R _ (leastClosed_closed R) dr)
      apply ih B (p ++ l₀) (r₀ ++ q) a b' k' (by omega) hreach'
      · rw [hP, ha, List.append_assoc]
      · rw [hQ, hr, List.append_assoc]
      · exact hd'

theorem terminalRule_exists (R : MixedRules N α) (I : Set N) (P Q : Word α) (c : α)
    (hw : P ++ [c] ++ Q ∈ grammarLanguage R I) : TerminalRule R I P Q c := by
  obtain ⟨A, hA, h⟩ := hw
  obtain ⟨k, hd, _⟩ := minimum_node_cost R A (P ++ [c] ++ Q) h
  exact terminalRule_of_cost R I P Q c (k + 1) A [] [] P Q k (by omega)
    (ReachingContext.root A hA) (by simp) (by simp) hd

theorem TerminalWitness.node_yield {R : MixedRules N α} {I : Set N} {P Q : Word α} {c : α}
    (w : TerminalWitness R I P Q c) : w.l ++ [c] ++ w.r ∈ LeastClosedLanguage R w.A := by
  apply leastClosed_closed R w.A
  refine ⟨w.pre ++ Sum.inr c :: w.post, w.rule, ?_⟩
  have h := rhs_realizes_append (LeastClosedLanguage R) w.pre (Sum.inr c :: w.post)
    w.l (c :: w.r) w.leftYield ⟨w.r, rfl, w.rightYield⟩
  simpa only [List.append_assoc, List.singleton_append] using h

/-- Splicing two witnesses with the same production, position and right
outer context. -/
theorem TerminalWitness.mix {R : MixedRules N α} {I : Set N} {P Q P' Q' : Word α} {c : α}
    (w : TerminalWitness R I P Q c) (w' : TerminalWitness R I P' Q' c)
    (hA : w.A = w'.A) (hrule : w.pre ++ Sum.inr c :: w.post = w'.pre ++ Sum.inr c :: w'.post)
    (he : w.pre.length = w'.pre.length) (hq : w.q = w'.q) :
    P ++ [c] ++ Q' ∈ grammarLanguage R I := by
  have hcut := equal_length_cut hrule he
  have hpost : w.post = w'.post := (List.cons.inj hcut.2).2
  have hy : w.l ++ [c] ++ w'.r ∈ LeastClosedLanguage R w.A := by
    apply leastClosed_closed R w.A
    refine ⟨w.pre ++ Sum.inr c :: w.post, w.rule, ?_⟩
    have hr : RhsRealizes (LeastClosedLanguage R) w.post w'.r := by
      rw [hpost]
      exact w'.rightYield
    have h := rhs_realizes_append (LeastClosedLanguage R) w.pre (Sum.inr c :: w.post)
      w.l (c :: w'.r) w.leftYield ⟨w'.r, rfl, hr⟩
    simpa only [List.append_assoc, List.singleton_append] using h
  have h := reaching_context_sound R I _ (leastClosed_spp R I) w.reach _ hy
  have heq : P ++ [c] ++ Q' = w.p ++ (w.l ++ [c] ++ w'.r) ++ w.q := by
    rw [w.prefixEq, w'.suffixEq, hq]
    simp only [List.append_assoc]
  rw [heq]
  exact h

namespace FlatDeletion

theorem removed_eq (n : Nat) : removed n = List.replicate (2 ^ n) Letter.a := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  unfold removed flatPrefix
  rw [← List.replicate_succ']
  congr 1
  omega

def zword (n i : Nat) : Word Letter :=
  List.replicate i Letter.a ++ [Letter.b] ++ List.replicate (2 ^ n - 1 - i) Letter.a

theorem zword_mem (n i : Nat) (hi : i < 2 ^ n) : zword n i ∈ deleted n := by
  refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
  · simp only [zword, List.length_append, List.length_replicate, List.length_singleton]
    omega
  · simp [zword]
  · intro h
    have h' : zword n i = removed n := h
    rw [removed_eq] at h'
    have hb : Letter.b ∈ zword n i := by simp [zword]
    rw [h'] at hb
    simp at hb

theorem language_no_tag_length (n : Nat) (w : Word Letter) (hw : w ∈ language n)
    (ht : Letter.tag ∉ w) : w.length = 2 ^ n := by
  rcases hw with hw | ⟨i, -, v, -, rfl⟩
  · exact hw.1
  · exact absurd (by simp [tagWord]) ht

theorem payload_replace_b (i : Nat) (x y : Word Letter)
    (h : x ++ Letter.b :: y ∈ payload i) : x ++ Letter.a :: y ∈ payload i := by
  obtain ⟨hl, ht⟩ := h
  exact ⟨by simpa using hl, by simpa using ht⟩

/-- Replacing any `b` by `a` keeps a word in `L♭_n`: every `b` lies in a
payload word. -/
theorem language_replace_b (n : Nat) (x y : Word Letter)
    (h : x ++ [Letter.b] ++ y ∈ language n) : x ++ [Letter.a] ++ y ∈ language n := by
  rcases h with h | ⟨i, hi, w, hw, he⟩
  · exact Or.inl (by simpa using payload_replace_b n x y (by simpa using h))
  · have he' : x ++ Letter.b :: y = tagWord i ++ w := by simpa using he
    rcases List.append_eq_append_iff.mp he' with ⟨a', ht, hs⟩ | ⟨c', hx, hw'⟩
    · cases a' with
      | nil =>
        simp only [List.append_nil] at ht
        simp only [List.nil_append] at hs
        refine Or.inr ⟨i, hi, Letter.a :: y, ?_, ?_⟩
        · exact payload_replace_b i [] y (by simpa [hs] using hw)
        · rw [← ht]
          simp
      | cons d a'' =>
        simp only [List.cons_append, List.cons.injEq] at hs
        have hm : Letter.b ∈ tagWord i := by rw [ht, ← hs.1]; simp
        simp [tagWord] at hm
    · refine Or.inr ⟨i, hi, c' ++ Letter.a :: y, ?_, ?_⟩
      · exact payload_replace_b i c' y (by rw [← hw']; exact hw)
      · rw [hx]
        simp

theorem suffix_replicate {Q r q : Word Letter} {m : Nat}
    (hQ : Q = List.replicate m Letter.a) (h : Q = r ++ q) :
    q = List.replicate q.length Letter.a := by
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, ?_⟩
  intro c hc
  have hc' : c ∈ Q := by rw [h]; exact List.mem_append_right r hc
  rw [hQ] at hc'
  exact List.eq_of_mem_replicate hc'

/-- The context bound at a node containing the `b` of `z_i`. -/
theorem flat_node_context_bound {M : Type _} (R : MixedRules N Letter) (I : Set N)
    (obs : Word Letter → M) (τ : N → M) (C : N → Set (Context Letter))
    (n ell : Nat) (hL : grammarLanguage R I = deleted n)
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (C A) ∩ fiber obs (τ A)))
    (hLen : ∀ A c, c ∈ C A → c.1.length + c.2.length ≤ ell)
    (mul : M → M → M) (happend : ∀ x y, obs (x ++ y) = mul (obs x) (obs y))
    (hType : obs [Letter.a] = obs [Letter.b])
    (A : N) (p q l r : Word Letter) (hreach : ReachingContext R I A p q)
    (hx : l ++ [Letter.b] ++ r ∈ LeastClosedLanguage R A)
    (hrestore : p ++ (l ++ [Letter.a] ++ r) ++ q = removed n) :
    p.length + q.length ≤ ell := by
  have ht : obs (l ++ [Letter.b] ++ r) = obs (l ++ [Letter.a] ++ r) := by
    simp only [happend, hType]
  have hy : p ++ (l ++ [Letter.a] ++ r) ++ q ∉ grammarLanguage R I := by
    rw [hL, hrestore]
    intro h
    exact h.2 rfl
  obtain ⟨c, hc, hcx, hcy⟩ := reachable_frame_separates R I obs τ C hC A p q _ _ hreach hx ht hy
  rw [hL] at hcx hcy
  have hfull : c.1 ++ (l ++ [Letter.a] ++ r) ++ c.2 ∈ language n := by
    have h := language_replace_b n (c.1 ++ l) (r ++ c.2)
      (by simpa only [List.append_assoc] using hcx.1)
    simpa only [List.append_assoc] using h
  have hcEq : c.1 ++ (l ++ [Letter.a] ++ r) ++ c.2 = removed n := by
    by_contra hne
    exact hcy ⟨hfull, hne⟩
  have he := congrArg List.length (hrestore.trans hcEq.symm)
  simp only [List.length_append] at he
  have hb := hLen A c hc
  omega

abbrev FlatCode (P : Finset (N × List (MixedSymbol N Letter))) (ell : Nat) :=
  (Σ p : {p // p ∈ P}, Fin p.val.2.length) × Fin (ell + 1)

theorem flatCode_card (P : Finset (N × List (MixedSymbol N Letter))) (ell : Nat) :
    Fintype.card (FlatCode P ell) = (∑ p ∈ P, p.2.length) * (ell + 1) := by
  classical
  have hs : (∑ x ∈ P.attach, x.val.2.length) = ∑ p ∈ P, p.2.length :=
    Finset.sum_attach P (fun p => p.2.length)
  simp [FlatCode, Fintype.card_prod, Fintype.card_sigma, hs]

/-- Example 6.8(iii), production form: `2^n ≤ (Σ|α|)(ℓ+1)`. -/
theorem flat_frame_production_lower_bound {M : Type _} (R : MixedRules N Letter) (I : Set N)
    (obs : Word Letter → M) (τ : N → M) (C : N → Set (Context Letter))
    (n ell : Nat) (hL : grammarLanguage R I = deleted n)
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (C A) ∩ fiber obs (τ A)))
    (hLen : ∀ A c, c ∈ C A → c.1.length + c.2.length ≤ ell)
    (mul : M → M → M) (happend : ∀ x y, obs (x ++ y) = mul (obs x) (obs y))
    (hType : obs [Letter.a] = obs [Letter.b])
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A, rhs) ∈ P) :
    2 ^ n ≤ (∑ p ∈ P, p.2.length) * (ell + 1) := by
  classical
  have hex : ∀ i : Fin (2 ^ n), Nonempty (TerminalWitness R I
      (List.replicate i.val Letter.a) (List.replicate (2 ^ n - 1 - i.val) Letter.a) Letter.b) := by
    intro i
    apply TerminalRule.nonempty_witness
    apply terminalRule_exists
    rw [hL]
    exact zword_mem n i.val i.isLt
  let W := fun i : Fin (2 ^ n) => Classical.choice (hex i)
  have hsuffix : ∀ i : Fin (2 ^ n), (W i).q.length ≤ ell := by
    intro i
    let w := W i
    have hrestore : w.p ++ (w.l ++ [Letter.a] ++ w.r) ++ w.q = removed n := by
      have h₁ : w.p ++ (w.l ++ [Letter.a] ++ w.r) ++ w.q =
          (w.p ++ w.l) ++ [Letter.a] ++ (w.r ++ w.q) := by simp only [List.append_assoc]
      rw [h₁, ← w.prefixEq, ← w.suffixEq, removed_eq,
        show [Letter.a] = List.replicate 1 Letter.a from rfl,
        List.replicate_append_replicate, List.replicate_append_replicate]
      congr 1
      have := i.isLt
      omega
    have hb := flat_node_context_bound R I obs τ C n ell hL hC hLen mul happend hType
      w.A w.p w.q w.l w.r w.reach w.node_yield hrestore
    change w.q.length ≤ ell
    omega
  let f : Fin (2 ^ n) → FlatCode P ell := fun i =>
    let w := W i
    (⟨⟨(w.A, w.pre ++ Sum.inr Letter.b :: w.post), hP _ _ w.rule⟩,
        ⟨w.pre.length, by
          change w.pre.length < (w.pre ++ Sum.inr Letter.b :: w.post).length
          simp only [List.length_append, List.length_cons]
          omega⟩⟩,
      ⟨w.q.length, by have h : w.q.length ≤ ell := hsuffix i; omega⟩)
  have hinj : Function.Injective f := by
    intro i i' h
    have hprod := congrArg (fun c : FlatCode P ell => c.1.1.val) h
    have he := congrArg (fun c : FlatCode P ell => c.1.2.val) h
    have hs := congrArg (fun c : FlatCode P ell => c.2.val) h
    change ((W i).A, (W i).pre ++ Sum.inr Letter.b :: (W i).post) =
      ((W i').A, (W i').pre ++ Sum.inr Letter.b :: (W i').post) at hprod
    change (W i).pre.length = (W i').pre.length at he
    change (W i).q.length = (W i').q.length at hs
    have hq : (W i).q = (W i').q := by
      rw [suffix_replicate rfl (W i).suffixEq, suffix_replicate rfl (W i').suffixEq, hs]
    have hm := (W i).mix (W i') (congrArg Prod.fst hprod) (congrArg Prod.snd hprod) he hq
    rw [hL] at hm
    have hlen := language_no_tag_length n _ hm.1 (by simp)
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    have h₁ := i.isLt
    have h₂ := i'.isLt
    exact Fin.ext (by omega)
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, flatCode_card] at h
  exact h

/-- Example 6.8(iii), total length: `4·2^n ≤ total²`, i.e. total length at
least `2^{n/2+1}`. -/
theorem flat_frame_total_length_squared {M : Type _} [Fintype N]
    (R : MixedRules N Letter) (I : Set N)
    (obs : Word Letter → M) (τ : N → M) (C : N → Finset (Context Letter))
    (n : Nat) (hL : grammarLanguage R I = deleted n)
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (↑(C A) : Set (Context Letter)) ∩ fiber obs (τ A)))
    (mul : M → M → M) (happend : ∀ x y, obs (x ++ y) = mul (obs x) (obs y))
    (hType : obs [Letter.a] = obs [Letter.b])
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A, rhs) ∈ P) :
    4 * 2 ^ n ≤ (productionLength P + frameLength C) ^ 2 := by
  classical
  let ell := frameLength C - 1
  have hLen : ∀ A c, c ∈ (↑(C A) : Set (Context Letter)) →
      c.1.length + c.2.length ≤ ell := by
    intro A c hc
    have hh := frame_length_charge C A c hc
    dsimp [ell]
    omega
  have hb := flat_frame_production_lower_bound R I obs τ (fun A => ↑(C A))
    n ell hL hC hLen mul happend hType P hP
  have hPne : 1 ≤ P.card := by
    have hw : zword n 0 ∈ grammarLanguage R I := by
      rw [hL]
      exact zword_mem n 0 (Nat.two_pow_pos n)
    obtain ⟨A, hA, hw⟩ := hw
    obtain ⟨k, ⟨rhs, hr, _⟩, _⟩ := minimum_node_cost R A _ hw
    exact Finset.card_pos.mpr ⟨(A, rhs), hP A rhs hr⟩
  have hbudget : (∑ p ∈ P, p.2.length) + (ell + 1) ≤ productionLength P + frameLength C := by
    rw [productionLength_eq_rhs_add_card]
    dsimp [ell]
    omega
  let a := ∑ p ∈ P, p.2.length
  let b := ell + 1
  let t := productionLength P + frameLength C
  have hbound : 2 ^ n ≤ a * b := hb
  have hsum : a + b ≤ t := hbudget
  have hi : ((2 : Nat) ^ n : Int) ≤ (a : Int) * (b : Int) := by exact_mod_cast hbound
  have hj : (a : Int) + (b : Int) ≤ (t : Int) := by exact_mod_cast hsum
  have hnn : 0 ≤ (a : Int) + (b : Int) := by positivity
  have hk : 4 * ((2 : Nat) ^ n : Int) ≤ (t : Int) ^ 2 := by
    nlinarith [sq_nonneg ((a : Int) - (b : Int)),
      mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ (t : Int) + ((a : Int) + (b : Int)) by omega)]
  have hn : 4 * 2 ^ n ≤ t ^ 2 := by exact_mod_cast hk
  exact hn

theorem untyped_flat_frame_total_length_squared [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (C : N → Finset (Context Letter))
    (n : Nat) (hL : grammarLanguage R I = deleted n)
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (↑(C A) : Set (Context Letter))))
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A, rhs) ∈ P) :
    4 * 2 ^ n ≤ (productionLength P + frameLength C) ^ 2 := by
  apply flat_frame_total_length_squared R I (forgetObservation : Word Letter → Unit)
    (fun _ => ()) C n hL _ (fun _ _ => ()) (fun _ _ => rfl) rfl P hP
  simpa only [forget_fiber, Set.inter_univ] using hC

theorem untyped_flat_frame_production_lower_bound (R : MixedRules N Letter) (I : Set N)
    (C : N → Set (Context Letter)) (n ell : Nat) (hL : grammarLanguage R I = deleted n)
    (hC : SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I) (C A)))
    (hLen : ∀ A c, c ∈ C A → c.1.length + c.2.length ≤ ell)
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A, rhs) ∈ P) :
    2 ^ n ≤ (∑ p ∈ P, p.2.length) * (ell + 1) := by
  apply flat_frame_production_lower_bound R I (forgetObservation : Word Letter → Unit)
    (fun _ => ()) C n ell hL _ hLen (fun _ _ => ()) (fun _ _ => rfl) rfl P hP
  simpa only [forget_fiber, Set.inter_univ] using hC

/-- The real form `2^{n/2+1} = 2√(2^n) ≤ total`. -/
theorem flat_frame_real_root (n total : Nat) (h : 4 * 2 ^ n ≤ total ^ 2) :
    2 * Real.sqrt ((2 : ℝ) ^ n) ≤ (total : ℝ) := by
  have hreal : 4 * (2 : ℝ) ^ n ≤ (total : ℝ) ^ 2 := by exact_mod_cast h
  have hnon : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hs : 0 ≤ Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt hnon
  have ht : (0 : ℝ) ≤ (total : ℝ) := by positivity
  by_contra! hb
  have hpos : 0 < 2 * Real.sqrt ((2 : ℝ) ^ n) + (total : ℝ) := by linarith
  have hm := mul_pos (sub_pos.mpr hb) hpos
  nlinarith

end FlatDeletion
end KuriyamaMathlib
