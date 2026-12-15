/-
Copyright (c) 2026 Takayuki Kuriyama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Takayuki Kuriyama
-/
import KuriyamaMathlib.Distribution.LegacyCFG

/-! Port of the historical componentwise observation and named-context
syntax. No historical grammar or learning semantics is imported. -/
namespace KuriyamaMathlib.LegacyMCFG

universe u v
abbrev Tuple (α : Type u) (d : Nat) := Fin d → Word α
abbrev WordTuple (α : Type u) (d : Nat) := Tuple α d

def tupleObservation {α : Type u} {M : Type v} {d : Nat}
    (obs : Word α → M) (x : WordTuple α d) : Fin d → M :=
  fun i => obs (x i)

theorem tupleObservation_refines {α : Type u} {M N : Type v} {d : Nat}
    (fine : Word α → N) (coarse : Word α → M)
    (π : N → M) (h : ∀ w, coarse w = π (fine w)) (x : WordTuple α d) :
    tupleObservation coarse x = fun i => π (tupleObservation fine x i) := by
  funext i
  exact h (x i)


variable {α : Type u}

/-- A raw named sentence context of arity `d`.

`chunks` are the terminal pieces around holes. `holes` records which tuple
component is placed at each hole occurrence. -/
structure RawNamedSentenceContext (α : Type u) (d : Nat) where
  chunks : List (Word α)
  holes : List (Fin d)

namespace RawNamedSentenceContext

variable {d : Nat}

/-- Well-formedness for paper-style named sentence contexts:
one more terminal chunk than holes, no duplicated named hole, and every named
hole appears. -/
def WellFormed (c : RawNamedSentenceContext α d) : Prop :=
  c.chunks.length = c.holes.length + 1 ∧
  c.holes.Nodup ∧
  ∀ i : Fin d, i ∈ c.holes

end RawNamedSentenceContext

/-- Well-formed named sentence contexts. -/
abbrev NamedSentenceContext (α : Type u) (d : Nat) :=
  { c : RawNamedSentenceContext α d // c.WellFormed }

/-- Total auxiliary filling operation for raw contexts.

On well-formed contexts this is the intended named-hole substitution.
Malformed cases are made total only to keep the function easy to use. -/
def fillNamedAux {d : Nat} (x : Tuple α d) : List (Fin d) → List (Word α) → Word α
  | [], [] => []
  | [], chunk :: _ => chunk
  | h :: hs, [] => x h ++ fillNamedAux x hs []
  | h :: hs, chunk :: chunks => chunk ++ x h ++ fillNamedAux x hs chunks

/-- Fill a raw named sentence context with a tuple. -/
def rawNamedFill {d : Nat} (c : RawNamedSentenceContext α d) (x : Tuple α d) :
    Word α :=
  fillNamedAux x c.holes c.chunks

/-- Fill a well-formed named sentence context with a tuple. -/
def namedFill : ∀ d : Nat, NamedSentenceContext α d → Tuple α d → Word α :=
  fun _ c x => rawNamedFill c.1 x


def NamedDistribution {d : Nat} (L : Set (Word α)) (x : Tuple α d) :
    Set (NamedSentenceContext α d) :=
  {c | namedFill d c x ∈ L}

def one (w : Word α) : Tuple α 1 := fun _ => w

def twoSided (l r : Word α) : NamedSentenceContext α 1 :=
  ⟨⟨[l, r], [0]⟩, by
    refine ⟨rfl, by simp, ?_⟩
    intro i
    simp [Subsingleton.elim i (0 : Fin 1)]⟩

@[simp] theorem namedFill_twoSided (l r : Word α) (x : Tuple α 1) :
    namedFill 1 (twoSided l r) x = l ++ x 0 ++ r := by
  simp [namedFill, rawNamedFill, fillNamedAux, twoSided]

/-- Every well-formed historical arity-one context is two-sided. -/
theorem exists_twoSided (c : NamedSentenceContext α 1) :
    ∃ l r, c = twoSided l r := by
  obtain ⟨⟨chunks, holes⟩, hlen, hnodup, hall⟩ := c
  change chunks.length = holes.length + 1 at hlen
  change holes.Nodup at hnodup
  change ∀ i : Fin 1, i ∈ holes at hall
  cases holes with
  | nil => simpa using hall 0
  | cons i holes =>
    cases holes with
    | cons j tail =>
      exfalso
      exact (List.nodup_cons.mp hnodup).1 (by simp [Subsingleton.elim i j])
    | nil =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      cases chunks with
      | nil => simp at hlen
      | cons l chunks =>
        cases chunks with
        | nil => simp at hlen
        | cons r rest =>
          have hr : rest = [] := by
            cases rest with
            | nil => rfl
            | cons z zs => simp at hlen
          subst rest
          exact ⟨l, r, rfl⟩

theorem namedDistribution_one_iff (L : Set (Word α)) (x y : Word α) :
    NamedDistribution L (one x) = NamedDistribution L (one y) ↔
      LegacyCFG.Distribution L x = LegacyCFG.Distribution L y := by
  constructor
  · intro h
    ext c
    rcases c with ⟨l, r⟩
    simpa [NamedDistribution, LegacyCFG.Distribution, one] using
      Set.ext_iff.mp h (twoSided l r)
  · intro h
    ext c
    obtain ⟨l, r, rfl⟩ := exists_twoSided c
    simpa [NamedDistribution, LegacyCFG.Distribution, one] using Set.ext_iff.mp h (l, r)

theorem namedSharesContext_one_iff (L : Set (Word α)) (x y : Word α) :
    (∃ c : NamedSentenceContext α 1, namedFill 1 c (one x) ∈ L ∧
      namedFill 1 c (one y) ∈ L) ↔ LegacyCFG.HaveSharedContext L x y := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨l, r, rfl⟩ := exists_twoSided c
    exact ⟨l, r, by simpa [one] using hc⟩
  · rintro ⟨l, r, h⟩
    exact ⟨twoSided l r, by simpa [one] using h⟩

end KuriyamaMathlib.LegacyMCFG
