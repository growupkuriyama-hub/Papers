import P13.GeneralEdition

/-! Sections 4 and 5.2 of the edition of 28 December 2026 for arbitrary MCFGs, in the
printed form. -/
open P13.General

-- Lemma 4.2: a parse of a shortest word with fewest nodes, any automaton without epsilon
-- transitions, and the bound |V|(n²+1)^f.
example {A N Q : Type} [Fintype N] [Fintype Q] (G : Grammar A N) (f : ℕ)
    (hF : ∀ X, G.fan X ≤ f) (step : Q → A → Q → Prop) (q₀ : Q) (F : Set Q) (χ : List A)
    (h1 : ∃ q ∈ F, Path step q₀ χ q)
    (h2 : ∀ w ∈ lang G, (∃ q ∈ F, Path step q₀ w q) → χ.length ≤ w.length)
    (T : PT G G.start) (h3 : T.yield = [χ])
    (h4 : ∀ T' : PT G G.start, T'.yield = [χ] → T.nodes ≤ T'.nodes) :
    T.height ≤ Fintype.card N * (Fintype.card Q^2 + 1)^f :=
  fewest_nodes_height hF h1 h2 T h3 h4

-- the automaton of a partial word of size m has (m+1)θ states
example {A T : Type} [Monoid T] [Fintype T] (Q : List (A ⊕ T)) :
    Fintype.card (Fin (Q.length+1) × T) = (Q.length+1) * Fintype.card T := by simp
#check @fits_iff_accepts

-- Lemma 5.3 (a), (b) and (c)
#check @Sel.der
#check @visits_drop
#check @savings_count
#check @visits_inserted
-- Lemma 5.4 and the bounds of Section 5.2
#check @residues_determine
#check @subtree_bound
#check @completion_bound
#check @short_completions

-- the visits of a tree with two leaves below the root come in postorder
example {A : Type} (G : Grammar A Bool) (br bl : List (List (Sym A)))
    (hr : (true, (⟨2, fun _ => false, br⟩ : Rule A Bool)) ∈ G.rules)
    (hl : (false, (⟨0, fun _ => true, bl⟩ : Rule A Bool)) ∈ G.rules) :
    ((visits (.node ⟨2, fun _ => false, br⟩ hr fun _ =>
      .node ⟨0, fun _ => true, bl⟩ hl fun i => i.elim0 : PT G true)).map Prod.fst) =
      [(false, ⟨0, fun _ => true, bl⟩), (false, ⟨0, fun _ => true, bl⟩),
        (true, ⟨2, fun _ => false, br⟩)] := rfl

-- a slot is filled by a nonempty word of its type, and slots may be adjacent
example {A S : Type*} [Semigroup S] (s : P11.FixedTyping.PosWord A →ₙ* S) (t u : S) (w : List A) :
    PFits s [Sum.inr t, Sum.inr u] w ↔ ∃ x y : P11.FixedTyping.PosWord A,
      w = x.val.toList ++ y.val.toList ∧ s x = t ∧ s y = u := by
  constructor
  · rintro ⟨x, v, rfl, hx, y, v', rfl, hy, rfl⟩
    exact ⟨x, y, by simp, hx, hy⟩
  · rintro ⟨x, y, rfl, hx, hy⟩
    exact ⟨x, _, rfl, hx, y, [], by simp, hy, rfl⟩

#print axioms fewest_nodes_height
#print axioms fits_iff_accepts
#print axioms visits_drop
#print axioms savings_count
#print axioms visits_inserted
#print axioms residues_determine
#print axioms subtree_bound
#print axioms short_completions
