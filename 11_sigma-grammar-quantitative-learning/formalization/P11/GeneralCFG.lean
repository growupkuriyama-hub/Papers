import P11.NullableCFGTable
import Mathlib.Data.List.Infix

/-! Binarization of finite CFGs with literal, arbitrarily long right-hand
sides. Tail labels are private to a production and never initial.
Only letters that occur in a right-hand side receive wrapper rules. -/

namespace P11.FixedTyping

open FreeMonoid

structure GeneralCFG (N A : Type*) where
  initial : Finset N
  rules : Finset (N × List (A ⊕ N))

namespace GeneralCFG
variable {N A : Type*} (G : GeneralCFG N A)

/-- Derivation trees for a sentential list. A nonterminal is expanded
at its leftmost occurrence before continuing with the remaining list. -/
inductive Parse (G : GeneralCFG N A) : List (A ⊕ N) → List A → Prop where
  | nil : Parse G [] []
  | letter {a rs v} : Parse G rs v → Parse G (.inl a :: rs) (a :: v)
  | step {X rhs rs u v} : (X, rhs) ∈ G.rules →
      Parse G rhs u → Parse G rs v → Parse G (.inr X :: rs) (u ++ v)

def lang : Set (FreeMonoid A) :=
  {w | ∃ X ∈ G.initial, ∃ u, G.Parse [.inr X] u ∧ ofList u = w}

noncomputable def presentationSize : ℕ := ∑ r ∈ G.rules, (r.2.length + 1)

def HasShort (T : ℕ) : Prop :=
  ∀ {X w}, G.Parse [.inr X] w → ∃ v, G.Parse [.inr X] v ∧ v.length ≤ T

private theorem Parse.nil_yield {G : GeneralCFG N A} {u : List A} (p : G.Parse [] u) :
    u = [] := by cases p; rfl

theorem Parse.append {G : GeneralCFG N A} {l r : List (A ⊕ N)} {u v : List A}
    (p : G.Parse l u) (q : G.Parse r v) : G.Parse (l ++ r) (u ++ v) := by
  induction p with
  | nil => exact q
  | letter _ ih => exact .letter ih
  | step hr h _ _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .step hr h ih

abbrev RuleName := ↥G.rules
abbrev Tail (r : G.RuleName) := {rs : List (A ⊕ N) // rs <:+ r.val.2}
abbrev Suffix := Σ r : G.RuleName, G.Tail r
abbrev Label := N ⊕ (A ⊕ G.Suffix)

private def old (X : N) : G.Label := .inl X
private def wrapper (a : A) : G.Label := .inr (.inl a)
private def tail (r : G.RuleName) (rs : List (A ⊕ N)) (hr : rs <:+ r.val.2) :
    G.Label := .inr (.inr ⟨r, ⟨rs, hr⟩⟩)

private def symbol : A ⊕ N → G.Label
  | .inl a => G.wrapper a
  | .inr X => G.old X

private def spelling : G.Label → List (A ⊕ N)
  | .inl X => [.inr X]
  | .inr (.inl a) => [.inl a]
  | .inr (.inr r) => r.2.val

private theorem spelling_symbol (x : A ⊕ N) : G.spelling (G.symbol x) = [x] := by
  cases x <;> rfl

private def startTail (r : G.RuleName) : G.Label := G.tail r r.val.2 (List.suffix_refl _)
private def endTail (r : G.RuleName) : G.Label := G.tail r [] List.nil_suffix

variable [DecidableEq N] [DecidableEq A]

instance suffixDecEq : DecidableEq G.Suffix := fun ⟨r, l⟩ ⟨s, m⟩ =>
  if h : r = s then by
    subst s
    exact decidable_of_iff (l.val = m.val) (by simp [Subtype.ext_iff])
  else isFalse (fun e => h (congrArg Sigma.fst e))

instance tailFintype (r : G.RuleName) : Fintype (G.Tail r) :=
  Fintype.ofFinset r.val.2.tails.toFinset (fun rs => by
    change rs ∈ r.val.2.tails.toFinset ↔ rs <:+ r.val.2
    rw [List.mem_toFinset, List.mem_tails])

private def terminalOf : A ⊕ N → Option A
  | .inl a => some a
  | .inr _ => none

def terminals : Finset A :=
  G.rules.biUnion fun r => (r.2.filterMap terminalOf).toFinset

omit [DecidableEq N] in
theorem terminals_spec (a : A) : a ∈ G.terminals ↔
    ∃ r ∈ G.rules, (Sum.inl a : A ⊕ N) ∈ r.2 := by
  simp only [terminals, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, x, hx, he⟩
    cases x with
    | inl b =>
      have hba : b = a := Option.some.inj he
      subst b
      exact ⟨r, hr, hx⟩
    | inr _ => simp [terminalOf] at he
  · rintro ⟨r, hr, ha⟩
    exact ⟨r, hr, .inl a, ha, rfl⟩

private def forkRule (s : G.Suffix) : Option (G.Label × G.Label × G.Label) :=
  match s.2 with
  | ⟨[], _⟩ => none
  | ⟨x :: rs, h⟩ =>
      some (G.tail s.1 (x :: rs) h, G.symbol x, G.tail s.1 rs ((List.suffix_cons x rs).trans h))

omit [DecidableEq N] [DecidableEq A] in
private theorem forkRule_inj (s t : G.Suffix) (p : G.Label × G.Label × G.Label)
    (hs : p ∈ G.forkRule s) (ht : p ∈ G.forkRule t) : s = t := by
  rcases s with ⟨r, ⟨l, h⟩⟩
  rcases t with ⟨r', ⟨l', h'⟩⟩
  cases l <;> cases l' <;> simp [forkRule, tail] at hs ht
  exact Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst (hs.trans ht.symm)))

/-- This binary table uses one entry rule and one terminal-free end
production per old rule. Each remaining suffix contributes one fork. -/
def binaryTable : NullableBinaryCFG.RuleTable G.Label A where
  initial := G.initial.image G.old
  empty := Finset.univ.image G.endTail
  letter := G.terminals.image fun a => (G.wrapper a, a)
  unit := Finset.univ.image fun r : G.RuleName => (G.old r.val.1, G.startTail r)
  pair := Finset.univ.filterMap G.forkRule G.forkRule_inj

abbrev binary := G.binaryTable.raw

private theorem binary_old_unit (r : G.RuleName) :
    G.binary.single (G.old r.val.1) (G.startTail r) :=
  Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩

private theorem binary_empty (r : G.RuleName) : G.binary.empty (G.endTail r) :=
  Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩

private theorem binary_letter {a : A} (ha : a ∈ G.terminals) :
    G.binary.terminal (G.wrapper a) a := Finset.mem_image.mpr ⟨a, ha, rfl⟩

private theorem binary_fork (r : G.RuleName) (x : A ⊕ N) (rs : List (A ⊕ N))
    (hs : x :: rs <:+ r.val.2) :
    G.binary.pair (G.tail r (x :: rs) hs) (G.symbol x)
      (G.tail r rs ((List.suffix_cons x rs).trans hs)) :=
  (Finset.mem_filterMap G.forkRule (f_inj := G.forkRule_inj)).mpr ⟨⟨r, ⟨x :: rs, hs⟩⟩, Finset.mem_univ _, rfl⟩

private theorem encode {rs : List (A ⊕ N)} {u : List A} (p : G.Parse rs u) :
    ∀ (r : G.RuleName) (hs : rs <:+ r.val.2),
      ∃ q : G.binary.Parse (G.tail r rs hs), q.yield = u := by
  induction p with
  | nil => intro r hs; exact ⟨.empty (G.binary_empty r), rfl⟩
  | @letter a rs v _ ih =>
    intro r hs
    have ht : a ∈ G.terminals := (G.terminals_spec a).2
      ⟨r.val, r.property, hs.subset (by simp)⟩
    obtain ⟨q, hq⟩ := ih r ((List.suffix_cons _ _).trans hs)
    exact ⟨.fork (G.binary_fork r (.inl a) rs hs) (.leaf (G.binary_letter ht)) q,
      by simp [NullableBinaryCFG.Parse.yield, hq]⟩
  | @step X rhs rs u v hr _ _ ihp ihq =>
    intro r hs
    let k : G.RuleName := ⟨(X,rhs), hr⟩
    obtain ⟨p, hp⟩ := ihp k (List.suffix_refl rhs)
    obtain ⟨q, hq⟩ := ihq r ((List.suffix_cons _ _).trans hs)
    exact ⟨.fork (G.binary_fork r (.inr X) rs hs) (.unit (G.binary_old_unit k) p) q,
      by simp [NullableBinaryCFG.Parse.yield, hp, hq]⟩

private theorem encode_old {X : N} {u : List A} (p : G.Parse [.inr X] u) :
    ∃ q : G.binary.Parse (G.old X), q.yield = u := by
  cases p with
  | @step _ rhs _ u₁ v h p q =>
    have hv := q.nil_yield
    let r : G.RuleName := ⟨(X, rhs), h⟩
    obtain ⟨p', hp'⟩ := G.encode p r (List.suffix_refl rhs)
    exact ⟨.unit (G.binary_old_unit r) p',
      by simp [NullableBinaryCFG.Parse.yield, hp', hv]⟩

private theorem decode {X : G.Label} (p : G.binary.Parse X) :
    G.Parse (G.spelling X) p.yield := by
  induction p with
  | empty h =>
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
    exact .nil
  | leaf h =>
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .letter .nil
  | unit h p ih =>
    obtain ⟨r, _, he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact List.append_nil p.yield ▸ Parse.step r.property ih .nil
  | fork h p q ihp ihq =>
    obtain ⟨⟨r, ⟨rs, hs⟩⟩, _, he⟩ := (Finset.mem_filterMap G.forkRule (f_inj := G.forkRule_inj)).mp h
    cases rs with
    | nil => simp [forkRule] at he
    | cons x rs =>
      simp only [forkRule, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [spelling_symbol] at ihp
      exact ihp.append ihq

theorem binary_old_yield (X : N) (w : List A) :
    (∃ p : G.binary.Parse (G.old X), p.yield = w) ↔ G.Parse [.inr X] w :=
  ⟨fun ⟨p, hp⟩ => hp ▸ G.decode p, G.encode_old⟩

theorem binary_lang : G.binary.lang = G.lang := by
  ext w
  constructor
  · rintro ⟨X, hX, p, rfl⟩
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    exact ⟨Y, hY, p.yield, G.decode p, rfl⟩
  · rintro ⟨X, hX, u, p, rfl⟩
    obtain ⟨q,hq⟩ := G.encode_old p
    exact ⟨G.old X, Finset.mem_image.mpr ⟨X,hX,rfl⟩, q, by rw [hq]⟩


omit [DecidableEq N] [DecidableEq A] in
theorem rhs_length_bound (r : G.RuleName) : r.val.2.length + 1 ≤ G.presentationSize := by
  exact Finset.single_le_sum (f := fun t : N × List (A ⊕ N) => t.2.length + 1)
    (fun _ _ => Nat.zero_le _) r.property

omit [DecidableEq N] [DecidableEq A] in
theorem rules_card_bound : G.rules.card ≤ G.presentationSize := by
  calc
    _ = ∑ _r ∈ G.rules, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.succ_le_succ (Nat.zero_le _))

omit [DecidableEq N] in
theorem terminals_card_bound : G.terminals.card ≤ G.presentationSize :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun ⟨_, rhs⟩ _ =>
    (List.toFinset_card_le _).trans ((List.length_filterMap_le _ rhs).trans (Nat.le_succ _))))

theorem suffix_card_bound : Fintype.card G.Suffix ≤ G.presentationSize := by
  have hs (r : G.RuleName) : Fintype.card (G.Tail r) ≤ r.val.2.length + 1 := by
    rw [show Fintype.card (G.Tail r) = r.val.2.tails.toFinset.card from
      Fintype.card_ofFinset .., ← List.length_tails]
    exact List.toFinset_card_le _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ r : G.RuleName, (r.val.2.length + 1) := Finset.sum_le_sum (fun r _ => hs r)
    _ = G.presentationSize := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach G.rules (fun r => r.2.length + 1)

theorem binary_size_bound : G.binaryTable.presentationSize ≤ 8 * G.presentationSize := by
  have he : G.binaryTable.empty.card ≤ G.presentationSize :=
    Finset.card_image_le.trans (by simpa using G.rules_card_bound)
  have hl : G.binaryTable.letter.card ≤ G.presentationSize :=
    Finset.card_image_le.trans G.terminals_card_bound
  have hu : G.binaryTable.unit.card ≤ G.presentationSize :=
    Finset.card_image_le.trans (by simpa using G.rules_card_bound)
  have hp : G.binaryTable.pair.card ≤ G.presentationSize := by
    let pick (s : G.Suffix) := (G.forkRule s).getD
      (G.endTail s.1, G.endTail s.1, G.endTail s.1)
    have h : G.binaryTable.pair.card ≤ (Finset.univ : Finset G.Suffix).card := by
      apply Finset.card_le_card_of_surjOn pick
      intro pair hp
      obtain ⟨s, hs, he⟩ := (Finset.mem_filterMap G.forkRule (f_inj := G.forkRule_inj)).mp hp
      exact ⟨s, hs, by simp [pick, he]⟩
    exact h.trans (by simpa using G.suffix_card_bound)
  unfold NullableBinaryCFG.RuleTable.presentationSize
  omega

omit [DecidableEq N] [DecidableEq A] in
private theorem shorten_list {T : ℕ} (hT : G.HasShort T)
    {rs : List (A ⊕ N)} {w : List A} (p : G.Parse rs w) :
    ∃ v, G.Parse rs v ∧ v.length ≤ rs.length * max 1 T := by
  induction p with
  | nil => exact ⟨[], .nil, by simp⟩
  | @letter a rs v _ ih =>
    obtain ⟨z, hz, hlen⟩ := ih
    refine ⟨a :: z, .letter hz, ?_⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hlen (le_max_left _ _)
  | @step X rhs rs u v hr p _ _ ih =>
    have hsing : G.Parse [.inr X] (u ++ []) := .step hr p .nil
    obtain ⟨u', hu', hu⟩ := hT hsing
    obtain ⟨v', hv', hv⟩ := ih
    refine ⟨u' ++ v', hu'.append hv', ?_⟩
    simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add hv (hu.trans (le_max_right _ _))

omit [DecidableEq N] [DecidableEq A] in
theorem size_pos (hL : G.lang.Nonempty) : 0 < G.presentationSize := by
  obtain ⟨_, X, _, u, hp, _⟩ := hL
  cases hp with
  | @step _ rhs _ _ _ hr _ _ =>
    exact (Nat.zero_lt_succ _).trans_le (G.rhs_length_bound ⟨(X, rhs), hr⟩)

omit [DecidableEq N] [DecidableEq A] in
private theorem singleton_letter_yield {a : A} {w : List A} (p : G.Parse [.inl a] w) :
    w = [a] := by
  cases p with
  | letter h => rw [h.nil_yield]

theorem binary_hasShort {T : ℕ} (hL : G.lang.Nonempty) (hT : G.HasShort T) :
    G.binary.HasShort (G.presentationSize * max 1 T) := by
  intro X p
  rcases X with X | a | ⟨r, rs, hs⟩
  · obtain ⟨v, hv, hlen⟩ := hT (G.decode p)
    obtain ⟨q, hq⟩ := G.encode_old hv
    have h := Nat.mul_le_mul (G.size_pos hL) (le_max_right 1 T)
    exact ⟨q, by rw [hq]; simpa using hlen.trans (by simpa using h)⟩
  · have hp := G.singleton_letter_yield (G.decode p)
    refine ⟨p, ?_⟩
    rw [hp]
    have h := Nat.mul_le_mul (G.size_pos hL) (le_max_left 1 T)
    simpa using h
  · obtain ⟨v, hv, hlen⟩ := G.shorten_list hT (G.decode p)
    obtain ⟨q, hq⟩ := G.encode hv r hs
    refine ⟨q, ?_⟩
    rw [hq]
    exact hlen.trans (Nat.mul_le_mul_right _
      (hs.length_le.trans ((Nat.le_succ _).trans (G.rhs_length_bound r))))

end GeneralCFG
end P11.FixedTyping
