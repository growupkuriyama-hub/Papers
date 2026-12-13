import P11.CFGPureExtension
import P11.GuardedBlocks
import Mathlib.Data.Finite.Prod

/-! Select one certified representative for every eligible pure
label/letter cell, uniformly using the many-sentinel polynomial.
Only productive labels require a reaching-context certificate. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension

open FreeMonoid
variable {N A M S : Type*} {G : BinaryCFG N A} {X : N}

structure PureTable (G : BinaryCFG N A) [Monoid M] (s : FreeMonoid A →* M)
    (eligible : A → Prop) (C : ℕ) where
  pick : N → A → Option ℕ
  sound : ∀ X a j, pick X a=some j → eligible a ∧ 0<j ∧ j≤C ∧
    ∃ p : G.Parse X, p.Pure a ∧ WordDist G.lang (ofList p.yield) ((FreeMonoid.of a)^j) ∧
      s (ofList p.yield)=s ((FreeMonoid.of a)^j)
  complete : ∀ X a, eligible a → (∃ p : G.Parse X, p.Pure a) →
    ∃ j, pick X a=some j

namespace PureTable

variable [Monoid M] {s : FreeMonoid A →* M} {eligible : A → Prop} {C : ℕ}

abbrev rules (t : PureTable G s eligible C) : Rules N A := pureRules t.pick

theorem safe (t : PureTable G s eligible C) : Safe G s t.rules :=
  pureRules_safe s t.pick (fun X a j h => (t.sound X a j h).2.2.2)

theorem length_le (t : PureTable G s eligible C) {w : List A} (h : t.rules X w) :
    w.length ≤ C := by
  obtain ⟨a,j,hpick,_,rfl⟩ := h
  rw [List.length_replicate]
  exact (t.sound X a j hpick).2.2.1

theorem count_le [Finite N] [Finite A] (t : PureTable G s eligible C) :
    Nat.card { z : N×List A // t.rules z.1 z.2 } ≤ Nat.card N*Nat.card A := by
  classical
  have hex (z : { z : N×List A // t.rules z.1 z.2 }) :
      ∃ a j, t.pick z.val.1 a=some j ∧ z.val.2=List.replicate j a := by
    obtain ⟨a,j,h,_,hw⟩ := z.property
    exact ⟨a,j,h,hw⟩
  choose a j h using hex
  have hi : Function.Injective (fun z : { z : N×List A // t.rules z.1 z.2 } => (z.val.1,a z)) := by
    intro u v he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have h3 := (h u).1
    change u.val.1=v.val.1 at h1
    change a u=a v at h2
    rw [h1,h2,(h v).1] at h3
    have h4 := Option.some.inj h3
    apply Subtype.ext
    exact Prod.ext h1 (by rw [(h u).2,(h v).2,← h4,← h2])
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ hi

theorem short_pure_literal (t : PureTable G s eligible C) {a : A}
    (hel : eligible a) (p : Deriv G t.rules X) (hp : p.Pure a) :
    ∃ j, 0<j ∧ j≤C ∧ t.rules X (List.replicate j a) := by
  obtain ⟨j,hj⟩ := t.complete X a hel ((pure_yield_iff s t.safe a).mp ⟨p,hp⟩)
  obtain ⟨_,hpos,hC,_⟩ := t.sound X a j hj
  exact ⟨j,hpos,hC,a,j,hj,hpos,rfl⟩

end PureTable

/-- Turn the many-sentinel result into a simultaneous table of
short alternatives, with the same bound for all labels and letters. -/
theorem exists_pure_table [Fintype N] [DecidableEq N] [Semigroup S] [Finite S]
    (s : PosWord A →ₙ* S) (hsub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (eligible : A → Prop) {q T r : ℕ} (hT : 1≤T) (hshort : HasShort G T)
    (hr : 0<r) (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hreach : ∀ X, Nonempty (G.Parse X) →
      ∃ Y ∈ G.initial, Nonempty (ParseContext G X Y))
    (hletter : ∀ a, eligible a → s (letter a)*s (letter a)=s (letter a) ∧
      GuardHypothesis (extendTyping s) K a q) :
    Nonempty (PureTable G (extendTyping s) eligible
      (manySentinelCost (Nat.card S) r q (Fintype.card N) T)) := by
  classical
  let C := manySentinelCost (Nat.card S) r q (Fintype.card N) T
  let good (X : N) (a : A) := eligible a ∧ ∃ p : G.Parse X, p.Pure a
  have witness (X : N) (a : A) (ha : good X a) :
      ∃ j, 0<j ∧ j≤C ∧ ∃ p : G.Parse X, p.Pure a ∧
        WordDist G.lang (ofList p.yield) ((FreeMonoid.of a)^j) ∧
        extendTyping s (ofList p.yield)=extendTyping s ((FreeMonoid.of a)^j) := by
    obtain ⟨p,hp⟩ := ha.2
    obtain ⟨Y,hY,⟨c⟩⟩ := hreach X ⟨p⟩
    obtain ⟨he,hguard⟩ := hletter a ha.1
    have htype : extendTyping s (FreeMonoid.of a) = (s (letter a) : WithOne S) :=
      extendTyping_pos s (letter a)
    obtain ⟨j,hj,hC,hjtype,hwd⟩ :=
      many_sentinels hsub K htype he hT hshort hguard hr hpower c hY p hp
    have hid : (↑(s (letter a)) : WithOne S)*(s (letter a) : WithOne S)=s (letter a) := by
      rw [← WithOne.coe_mul,he]
    exact ⟨j,hj,hC,p,hp,hwd p hp,(p.pure_word_type (extendTyping s) htype hid hp).trans hjtype.symm⟩
  let pick (X : N) (a : A) : Option ℕ := if h : good X a then some (witness X a h).choose else none
  refine ⟨⟨pick,?_,?_⟩⟩
  · intro X a j h
    by_cases hgood : good X a
    · have he : (witness X a hgood).choose=j := Option.some.inj (by simpa [pick,hgood] using h)
      exact ⟨hgood.1,he ▸ (witness X a hgood).choose_spec⟩
    · simp [pick,hgood] at h
  · intro X a ha hp
    have hgood : good X a := ⟨ha,hp⟩
    exact ⟨_,dif_pos hgood⟩

end P11.FixedTyping.BinaryCFG.LiteralExtension
