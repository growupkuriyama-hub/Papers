import P11.CanonicalTreeEval

namespace P11.GroundTrees.MarkerDecoder

/-- Sequential parameter fillings, with the second filling applied inside
    each image of the first. The labels are numeric, not traversal indices. -/
def composeFill (outer inner : Nat → Option Tree) (i : Nat) : Option Tree :=
  (inner i).bind (instantiate outer)

mutual
  theorem instantiate_compose (outer inner : Nat → Option Tree) :
      ∀ s t, instantiate inner s = some t →
        instantiate outer t = instantiate (composeFill outer inner) s
    | .node f ss,t,h => by
      by_cases hf : f % 2 = 0
      · cases hs : instantiateForest inner ss with
        | none => simp [instantiate,hf,hs] at h
        | some ts =>
          have he : .node f ts = t := by simpa [instantiate,hf,hs] using h
          subst t
          simp [instantiate,hf,instantiateForest_compose outer inner ss ts hs]
      · cases ss with
        | nil =>
          have he : inner (f/2) = some t := by simpa [instantiate,hf] using h
          simp [instantiate,hf,composeFill,he]
        | cons x xs => simp [instantiate,hf] at h
  theorem instantiateForest_compose (outer inner : Nat → Option Tree) :
      ∀ ss ts, instantiateForest inner ss = some ts →
        instantiateForest outer ts = instantiateForest (composeFill outer inner) ss
    | [],ts,h => by cases h; rfl
    | s::ss,ts,h => by
      cases h₁ : instantiate inner s with
      | none => simp [instantiateForest,h₁] at h
      | some t =>
        cases h₂ : instantiateForest inner ss with
        | none => simp [instantiateForest,h₁,h₂] at h
        | some ys =>
          have he : t::ys = ts := by simpa [instantiateForest,h₁,h₂] using h
          subst ts
          simp only [instantiateForest,← instantiate_compose outer inner s t h₁,
            ← instantiateForest_compose outer inner ss ys h₂]
end

mutual
  theorem instantiate_none (outer inner : Nat → Option Tree) :
      ∀ s, instantiate inner s = none → instantiate (composeFill outer inner) s = none
    | .node f ss,h => by
      by_cases hf : f % 2 = 0
      · cases hs : instantiateForest inner ss with
        | none => simp [instantiate,hf,instantiateForest_none outer inner ss hs]
        | some ts => simp [instantiate,hf,hs] at h
      · cases ss with
        | nil =>
          have he : inner (f/2) = none := by simpa [instantiate,hf] using h
          simp [instantiate,hf,composeFill,he]
        | cons x xs => simp [instantiate,hf]
  theorem instantiateForest_none (outer inner : Nat → Option Tree) :
      ∀ ss, instantiateForest inner ss = none →
        instantiateForest (composeFill outer inner) ss = none
    | [],h => by cases h
    | s::ss,h => by
      cases h₁ : instantiate inner s with
      | none => simp [instantiateForest,instantiate_none outer inner s h₁]
      | some t =>
        cases h₂ : instantiateForest inner ss with
        | none =>
          cases h' : instantiate (composeFill outer inner) s <;>
            simp [instantiateForest,h',instantiateForest_none outer inner ss h₂]
        | some ys => simp [instantiateForest,h₁,h₂] at h
end

/-- Substitution fusion is true on the entire partial evaluator, including
    malformed inputs and missing variables, rather than just examples
    whose two successes were supplied as hypotheses. -/
theorem instantiate_fusion (outer inner : Nat → Option Tree) (s : Tree) :
    (instantiate inner s).bind (instantiate outer) =
      instantiate (composeFill outer inner) s := by
  cases hs : instantiate inner s with
  | none => exact (instantiate_none outer inner s hs).symm
  | some t => exact instantiate_compose outer inner s t hs

theorem composeFill_assoc (a b c : Nat → Option Tree) :
    composeFill a (composeFill b c) = composeFill (composeFill a b) c := by
  funext i
  cases h : c i with
  | none => simp [composeFill,h]
  | some t => simpa only [composeFill,h,Option.bind_some] using instantiate_fusion a b t

end P11.GroundTrees.MarkerDecoder
