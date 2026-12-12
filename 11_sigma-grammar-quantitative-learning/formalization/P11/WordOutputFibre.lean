import P11.WordLearnerEvidence

/-! Lemma 3.5 on the concrete word CFG and observation model. The
two exclusion conclusions quantify over arbitrary eligible operators
and learners, not just the direct word learner above. -/

namespace P11.FixedTyping.NullableBinaryCFG

open FreeMonoid

variable {N A M H : Type*} [Monoid M]

def filterOutput (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M) (output : Set M) :
    NullableBinaryCFG (N × M) A :=
  { G.typed s with initial := {X | X.1 ∈ G.initial ∧ X.2 ∈ output} }

private def filterIn {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M} {output : Set M}
    {X : N × M} (p : (G.typed s).Parse X) : (G.filterOutput s output).Parse X :=
  match p with
  | .empty h => .empty h
  | .leaf h => .leaf h
  | .unit h q => .unit h (filterIn q)
  | .fork h q r => .fork h (filterIn q) (filterIn r)

private def filterOut {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M} {output : Set M}
    {X : N × M} (p : (G.filterOutput s output).Parse X) : (G.typed s).Parse X :=
  match p with
  | .empty h => .empty h
  | .leaf h => .leaf h
  | .unit h q => .unit h (filterOut q)
  | .fork h q r => .fork h (filterOut q) (filterOut r)

@[simp] private theorem filterIn_yield {G : NullableBinaryCFG N A}
    {s : FreeMonoid A →* M} {output : Set M} {X : N × M} (p : (G.typed s).Parse X) :
    (filterIn (output := output) p).yield = p.yield := by
  induction p <;> simp [filterIn, Parse.yield, *]

@[simp] private theorem filterOut_yield {G : NullableBinaryCFG N A}
    {s : FreeMonoid A →* M} {output : Set M} {X : N × M} (p : (G.filterOutput s output).Parse X) :
    (filterOut p).yield = p.yield := by
  induction p <;> simp [filterOut, Parse.yield, *]

theorem filterOutput_lang (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M) (output : Set M) :
    (G.filterOutput s output).lang = G.lang ∩ s ⁻¹' output := by
  ext w
  constructor
  · rintro ⟨X, ⟨hX, ht⟩, p, rfl⟩
    let q := filterOut p
    refine ⟨⟨X.1, hX, q.eraseTypes, by simp [q]⟩, ?_⟩
    have hq := q.yield_type
    rw [show q.yield = p.yield from filterOut_yield p] at hq
    change s (ofList p.yield) ∈ output
    rw [hq]
    exact ht
  · rintro ⟨⟨X, hX, p, rfl⟩, ht⟩
    exact ⟨(X, s (ofList p.yield)), ⟨hX, ht⟩,
      filterIn (p.annotate (s := s)), by simp⟩

theorem filter_wordSubst {L : Set (FreeMonoid A)} {s : FreeMonoid A →* M}
    (hs : WordSubst L s) (output : Set M) : WordSubst (L ∩ s ⁻¹' output) s := by
  rintro x y hty ⟨l, r, hx, hy⟩ u v
  have hd := hs hty ⟨l, r, hx.1, hy.1⟩ u v
  have he : s (u*x*v) = s (u*y*v) := by simp [hty]
  constructor
  · intro hw
    refine ⟨hd.mp hw.1, ?_⟩
    change s (u*y*v) ∈ output
    rw [← he]
    exact hw.2
  · intro hw
    refine ⟨hd.mpr hw.1, ?_⟩
    change s (u*x*v) ∈ output
    rw [he]
    exact hw.2

theorem filterOutput_positiveSubst {S : Type*} [Semigroup S] {s : PosWord A →ₙ* S}
    {G : NullableBinaryCFG N A} (hs : PositiveWordSubst G.lang s) (output : Set (WithOne S)) :
    PositiveWordSubst (G.filterOutput (extendTyping s) output).lang s := by
  rw [filterOutput_lang]
  intro x y ht
  apply filter_wordSubst (wordSubst_extendTyping hs) output
  simp [ht]

theorem fibre_characteristic_exclusion (G : NullableBinaryCFG N A)
    (s : FreeMonoid A →* M) (output : Set M) {op : Set (FreeMonoid A) → H}
    {lang : H → Set (FreeMonoid A)} {C C' : Set (FreeMonoid A)}
    (hd : (G.lang \ (G.filterOutput s output).lang).Nonempty)
    (hC : CharSample op lang G.lang C) (hC' : CharSample op lang (G.filterOutput s output).lang C') :
    (C ∩ (G.lang \ (G.filterOutput s output).lang)).Nonempty :=
  characteristic_exclusion (by rw [filterOutput_lang]; exact Set.inter_subset_left) hd hC hC'

theorem fibre_lock_exclusion [Encodable (FreeMonoid A)] (G : NullableBinaryCFG N A)
    (s : FreeMonoid A →* M) (output : Set M) {hyp : List (FreeMonoid A) → H}
    {lang : H → Set (FreeMonoid A)} {σ : List (FreeMonoid A)}
    (hd : (G.lang \ (G.filterOutput s output).lang).Nonempty)
    (hpos : (G.filterOutput s output).lang.Nonempty) (hσ : SemanticLock hyp lang G.lang σ)
    (hlearner : TxtExOn hyp lang (G.filterOutput s output).lang) :
    ∃ w ∈ σ, w ∈ G.lang \ (G.filterOutput s output).lang :=
  semantic_lock_exclusion (by rw [filterOutput_lang]; exact Set.inter_subset_left) hd hpos hσ hlearner

end P11.FixedTyping.NullableBinaryCFG
