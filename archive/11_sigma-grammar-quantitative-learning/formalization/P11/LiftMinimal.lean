import P11.LegalGrammarChart

namespace P11

universe u v w z

section Thickness
variable {S : Type u} {O : S → Type v} {N : S → Type w}

def typedCap {B : S → Type z} (h : (i : S) → O i → B i)
    (derives : (i : S) → N i → O i → Prop) (size : (i : S) → O i → Nat)
    (M : Nat) : Prop :=
  ∀ i X x, derives i X x → ∃ y, derives i X y ∧ h i y = h i x ∧ size i y ≤ M

/-- Least cap over the least sizes of all realized fibres.
    For a finite family of fibres this is the maximum of their minima. -/
noncomputable def typedThickness {B : S → Type z} (h : (i : S) → O i → B i)
    (D : (i : S) → N i → O i → Prop) (size : (i : S) → O i → Nat)
    (finiteCap : ∃ M, typedCap h D size M) : Nat := by
  classical
  exact Nat.find finiteCap

theorem typedCap_exists {B : S → Type z} [Finite S] [∀ i, Finite (N i)]
    [∀ i, Finite (B i)] (h : (i : S) → O i → B i)
    (D : (i : S) → N i → O i → Prop) (size : (i : S) → O i → Nat) :
    ∃ M, typedCap h D size M := by
  classical
  let T := Σ i, N i × B i
  letI : Fintype S := Fintype.ofFinite S
  letI (i : S) : Fintype (N i) := Fintype.ofFinite (N i)
  letI (i : S) : Fintype (B i) := Fintype.ofFinite (B i)
  let v (p : T) := if h' : ∃ x, D p.1 p.2.1 x ∧ h p.1 x = p.2.2 then size p.1 (Classical.choose h') else 0
  refine ⟨Finset.univ.sup v,?_⟩
  intro i X x hx
  let p : T := ⟨i,X,h i x⟩
  have hp : ∃ y, D p.1 p.2.1 y ∧ h p.1 y = p.2.2 := ⟨x,hx,rfl⟩
  obtain ⟨hy,he⟩ := Classical.choose_spec hp
  refine ⟨Classical.choose hp,hy,he,?_⟩
  exact (show size i (Classical.choose hp) ≤ v p by unfold v; rw [dif_pos hp]).trans
    (Finset.le_sup (f := v) (Finset.mem_univ p))

theorem typedThickness_mono {B : S → Type z} {B' : S → Type*}
    {h : (i : S) → O i → B i} {h' : (i : S) → O i → B' i}
    {D : (i : S) → N i → O i → Prop} {size : (i : S) → O i → Nat}
    (refines : ∀ i x y, h' i x = h' i y → h i x = h i y)
    (old : ∃ M, typedCap h D size M) (new : ∃ M, typedCap h' D size M) :
    typedThickness h D size old ≤ typedThickness h' D size new := by
  classical
  apply Nat.find_min' old
  intro i X x hx
  obtain ⟨y,hy,he,hs⟩ := Nat.find_spec new i X x hx
  exact ⟨y,hy,refines i y x he,hs⟩

end Thickness
end P11

namespace P11.GroundTrees.MarkerDecoder
variable {ranks : Nat → Option Nat} {j k : Nat}

def groundEnv (ts : Fin j → LegalValue ranks 0) (i : Nat) : Option Tree :=
  if hi : i < j then some (ts ⟨i,hi⟩).val.val else none

theorem groundFill_total (s : LegalValue ranks j) (ts : Fin j → LegalValue ranks 0) :
    ∃ w, instantiate (groundEnv ts) s.val.val = some w ∧
      hasRank 0 w = true ∧ alphabetTree ranks w := by
  obtain ⟨js,hs,hp⟩ := (hasRank_spec _ _).mp s.val.property
  have ha (i) (hi : i ∈ js) : ∃ u, groundEnv ts i = some u ∧ holeLabels u = some [] := by
    have hlt := List.mem_range.mp (hp.mem_iff.mp hi)
    exact ⟨_,by simp [groundEnv,hlt],rank_zero_labels (ts ⟨i,hlt⟩).val⟩
  obtain ⟨w,hw,hl⟩ := instantiate_closed (groundEnv ts) s.val.val js hs ha
  refine ⟨w,hw,(hasRank_spec _ _).mpr ⟨[],hl,by simp⟩,?_⟩
  apply alphabet_instantiate (env := groundEnv ts) _ _ _ s.property hw
  intro i u hu
  by_cases hi : i < j
  · have he : (ts ⟨i,hi⟩).val.val = u := by simpa [groundEnv,hi] using hu
    exact he ▸ (ts ⟨i,hi⟩).property
  · simp [groundEnv,hi] at hu

def groundFill (s : LegalValue ranks j) (ts : Fin j → LegalValue ranks 0) : LegalValue ranks 0 :=
  match he : instantiate (groundEnv ts) s.val.val with
  | none => False.elim (by obtain ⟨w,h,_⟩ := groundFill_total s ts; simp [he] at h)
  | some w => ⟨⟨w,by
      obtain ⟨u,hu,hr,_⟩ := groundFill_total s ts
      exact (Option.some.inj (hu.symm.trans he)) ▸ hr⟩,by
      obtain ⟨u,hu,_,ha⟩ := groundFill_total s ts
      exact (Option.some.inj (hu.symm.trans he)) ▸ ha⟩

theorem groundFill_spec (s : LegalValue ranks j) (ts : Fin j → LegalValue ranks 0) :
    instantiate (groundEnv ts) s.val.val = some (groundFill s ts).val.val := by
  unfold groundFill
  split
  · rename_i h
    obtain ⟨u,hu,_⟩ := groundFill_total s ts
    simp [h] at hu
  · assumption

section Observer
variable {A : Type*} (observe : LegalValue ranks 0 → A)

/-- An independent ground observer and its evaluation of every parameter
    context on assigned values. The law is precisely the ground-tree
    substitution law of a tree-algebra evaluation. -/
structure TermFunctions where
  eval : ∀ j, LegalValue ranks j → (Fin j → A) → A
  ground : ∀ j s ts, eval j s (fun i => observe (ts i)) = observe (groundFill s ts)

variable {B : Fin (k+1) → Type*} (h' : (i : Fin (k+1)) → LegalValue ranks i.val → B i)

abbrev groundSort (k : Nat) : Fin (k+1) := ⟨0,by omega⟩

/-- Consequence of the homomorphism law for the genuine unary templates
    Y(t₀,…,t_{j-1}); only those tests are used in minimality. -/
def preservesGroundTests : Prop :=
  ∀ (i : Fin (k+1)) (ts : Fin i.val → LegalValue ranks 0),
    ∃ f : B i → B (groundSort k),
      ∀ s, h' (groundSort k) (groundFill s ts) = f (h' i s)

theorem canonical_kernel (E : TermFunctions observe) (onto : Function.Surjective observe)
    (agrees : ∀ x y, h' (groundSort k) x = h' (groundSort k) y → observe x = observe y)
    (tests : preservesGroundTests h') (i : Fin (k+1)) {x y : LegalValue ranks i.val}
    (he : h' i x = h' i y) : E.eval i.val x = E.eval i.val y := by
  funext a
  let ts (l : Fin i.val) := Classical.choose (onto (a l))
  have eq : (fun l => observe (ts l)) = a := funext (fun l => Classical.choose_spec (onto (a l)))
  obtain ⟨f,hf⟩ := tests i ts
  rw [← eq, E.ground i.val x ts, E.ground i.val y ts]
  exact agrees _ _ ((hf x).trans ((congrArg f he).trans (hf y).symm))

/-- Proposition 4.1, including its typed-thickness consequence, for
    the same untyped derivation fibres under both observers. -/
theorem canonical_thickness (E : TermFunctions observe) (onto : Function.Surjective observe)
    (agrees : ∀ x y, h' (groundSort k) x = h' (groundSort k) y → observe x = observe y)
    (tests : preservesGroundTests h') {N : Fin (k+1) → Type*}
    (D : (i : Fin (k+1)) → N i → LegalValue ranks i.val → Prop)
    (size : (i : Fin (k+1)) → LegalValue ranks i.val → Nat)
    (cap : ∃ M, typedCap h' D size M) :
    ∃ canonicalCap : ∃ M, typedCap (fun i : Fin (k+1) => E.eval i.val) D size M,
      typedThickness (fun i : Fin (k+1) => E.eval i.val) D size canonicalCap ≤ typedThickness h' D size cap := by
  have he i x y (he : h' i x = h' i y) := canonical_kernel observe h' E onto agrees tests i he
  have hc : ∃ M, typedCap (fun i : Fin (k+1) => E.eval i.val) D size M := by
    obtain ⟨M,hM⟩ := cap
    refine ⟨M,?_⟩
    intro i X x hx
    obtain ⟨y,hy,hyx,hm⟩ := hM i X x hx
    exact ⟨y,hy,he i y x hyx,hm⟩
  exact ⟨hc,typedThickness_mono he hc cap⟩

end Observer
end P11.GroundTrees.MarkerDecoder
