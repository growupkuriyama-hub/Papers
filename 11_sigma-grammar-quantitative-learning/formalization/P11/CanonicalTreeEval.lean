import P11.LiftMinimal

namespace P11.GroundTrees.MarkerDecoder

variable {A : Type*} {ranks : Nat → Option Nat}

mutual
  /-- Evaluate a parameter tree in the terminal algebra under an assignment.
      Only ranked, alphabet-legal trees enter the canonical observer. -/
  def evaluateTree (alg : Nat → List A → A) (a : Nat → A) : Tree → A
    | .node f ts => if f % 2 = 0 then alg (f/2) (evaluateForest alg a ts) else a (f/2)
  def evaluateForest (alg : Nat → List A → A) (a : Nat → A) : List Tree → List A
    | [] => []
    | t::ts => evaluateTree alg a t :: evaluateForest alg a ts
end

mutual
  theorem evaluate_instantiated (alg : Nat → List A → A) (a b : Nat → A)
      (env : Nat → Option Tree) (H : ∀ i t, env i = some t → a i = evaluateTree alg b t) :
      ∀ s t, instantiate env s = some t → evaluateTree alg a s = evaluateTree alg b t
    | .node f ss,t,ht => by
      by_cases hf : f % 2 = 0
      · cases h : instantiateForest env ss with
        | none => simp [instantiate,hf,h] at ht
        | some ts =>
          have he : Tree.node f ts = t := by simpa [instantiate,hf,h] using ht
          subst t
          simp [evaluateTree,hf,evaluate_instantiatedForest alg a b env H ss ts h]
      · cases ss with
        | nil => exact (by simpa [evaluateTree,hf] using H _ _ (by simpa [instantiate,hf] using ht))
        | cons x xs => simp [instantiate,hf] at ht
  theorem evaluate_instantiatedForest (alg : Nat → List A → A) (a b : Nat → A)
      (env : Nat → Option Tree) (H : ∀ i t, env i = some t → a i = evaluateTree alg b t) :
      ∀ ss ts, instantiateForest env ss = some ts → evaluateForest alg a ss = evaluateForest alg b ts
    | [],_,h => by cases h; rfl
    | s::ss,ts,h => by
      cases ht : instantiate env s with
      | none => simp [instantiateForest,ht] at h
      | some t =>
        cases hs : instantiateForest env ss with
        | none => simp [instantiateForest,ht,hs] at h
        | some ys =>
          have he : t::ys = ts := by simpa [instantiateForest,ht,hs] using h
          subst ts
          simp [evaluateForest,evaluate_instantiated alg a b env H s t ht,
            evaluate_instantiatedForest alg a b env H ss ys hs]
end

def groundObserver (alg : Nat → List A → A) (defaultValue : A) (t : LegalValue ranks 0) : A :=
  evaluateTree alg (fun _ => defaultValue) t.val.val

def canonicalTreeFunctions (alg : Nat → List A → A) (defaultValue : A) :
    TermFunctions (groundObserver (ranks := ranks) alg defaultValue) where
  eval j s a := evaluateTree alg (fun i => if hi : i < j then a ⟨i,hi⟩ else defaultValue) s.val.val
  ground j s ts := by
    apply evaluate_instantiated alg _ _ (groundEnv ts) _ _ _ (groundFill_spec s ts)
    intro i t ht
    by_cases hi : i < j
    · have e : (ts ⟨i,hi⟩).val.val = t := by simpa [groundEnv,hi] using ht
      simp [groundObserver,hi,e]
    · simp [groundEnv,hi] at ht

/-- Minimality for the actual terminal-algebra term functions, not just
    an arbitrary family stipulated to satisfy the substitution law. -/
theorem terminal_lift_minimal {k : Nat} {B : Fin (k+1) → Type*}
    (h' : (i : Fin (k+1)) → LegalValue ranks i.val → B i)
    (alg : Nat → List A → A) (z : A)
    (onto : Function.Surjective (groundObserver (ranks := ranks) alg z))
    (agrees : ∀ x y, h' (groundSort k) x = h' (groundSort k) y →
      groundObserver alg z x = groundObserver alg z y)
    (tests : preservesGroundTests h') (i : Fin (k+1))
    {x y : LegalValue ranks i.val} (he : h' i x = h' i y) :
    (canonicalTreeFunctions (ranks := ranks) alg z).eval i.val x = (canonicalTreeFunctions (ranks := ranks) alg z).eval i.val y :=
  canonical_kernel _ h' (canonicalTreeFunctions (ranks := ranks) alg z) onto agrees tests i he

/-- Factor the canonical type through the *realized* refined type,
    without requiring values for unattained observer states. -/
theorem terminal_lift_factor {k : Nat} {B : Fin (k+1) → Type*}
    (h' : (i : Fin (k+1)) → LegalValue ranks i.val → B i)
    (alg : Nat → List A → A) (z : A)
    (onto : Function.Surjective (groundObserver (ranks := ranks) alg z))
    (agrees : ∀ x y, h' (groundSort k) x = h' (groundSort k) y →
      groundObserver alg z x = groundObserver alg z y)
    (tests : preservesGroundTests h') (i : Fin (k+1)) :
    ∃ p : Set.range (h' i) → Set.range ((canonicalTreeFunctions (ranks := ranks) alg z).eval i.val),
      ∀ x, (p ⟨h' i x,⟨x,rfl⟩⟩).val = (canonicalTreeFunctions (ranks := ranks) alg z).eval i.val x := by
  classical
  let f := (canonicalTreeFunctions (ranks := ranks) alg z).eval i.val
  let p (q : Set.range (h' i)) := f (Classical.choose q.property)
  refine ⟨fun q => ⟨p q,⟨_,rfl⟩⟩,?_⟩
  intro x
  exact terminal_lift_minimal h' alg z onto agrees tests i
    (Classical.choose_spec (show ∃ y, h' i y = h' i x from ⟨x,rfl⟩))

theorem terminal_lift_thickness {k : Nat} {B : Fin (k+1) → Type*}
    (h' : (i : Fin (k+1)) → LegalValue ranks i.val → B i)
    (alg : Nat → List A → A) (z : A)
    (onto : Function.Surjective (groundObserver (ranks := ranks) alg z))
    (agrees : ∀ x y, h' (groundSort k) x = h' (groundSort k) y →
      groundObserver alg z x = groundObserver alg z y)
    (tests : preservesGroundTests h') {N : Fin (k+1) → Type*}
    (D : (i : Fin (k+1)) → N i → LegalValue ranks i.val → Prop)
    (size : (i : Fin (k+1)) → LegalValue ranks i.val → Nat)
    (cap : ∃ M, typedCap h' D size M) :
    ∃ canonicalCap : ∃ M, typedCap
        (fun i : Fin (k+1) => (canonicalTreeFunctions (ranks := ranks) alg z).eval i.val) D size M,
      typedThickness (fun i : Fin (k+1) => (canonicalTreeFunctions (ranks := ranks) alg z).eval i.val) D size
        canonicalCap ≤ typedThickness h' D size cap :=
  canonical_thickness (groundObserver alg z) h' (canonicalTreeFunctions (ranks := ranks) alg z)
    onto agrees tests D size cap

end P11.GroundTrees.MarkerDecoder
