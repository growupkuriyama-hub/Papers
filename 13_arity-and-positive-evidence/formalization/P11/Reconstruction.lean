import P11.Contexts

namespace P11

universe u v w

variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S}
variable {ops : Set (TypedOp O B h)}

/-- The three candidate families, here for one sample. Finiteness and
    completeness of covers are only needed for the later size theorem. -/
structure Candidates (ops : Set (TypedOp O B h)) (obs : S) where
  sub : (i : S) → Set (O i)
  subGen : ∀ i x, x ∈ sub i → Generated ops i x
  con : (i : S) → Set (O i → O obs)
  conTerm : ∀ i c, c ∈ con i → LinearContext ops i obs c
  funs : Set (TypedOp O B h)
  funAllowed : funs ⊆ ops

namespace Candidates
variable (C : Candidates ops obs)

abbrev Available (i : S) := {x : O i // x ∈ C.sub i}

def edge (D : Set (O obs)) {i : S} (x y : C.Available i) : Prop :=
  h i x.val = h i y.val ∧ ∃ c ∈ C.con i, c x.val ∈ D ∧ c y.val ∈ D

def equiv (D : Set (O obs)) (i : S) : Setoid (C.Available i) where
  r := Relation.EqvGen (C.edge D)
  iseqv := ⟨Relation.EqvGen.refl, (fun e => Relation.EqvGen.symm _ _ e), (fun e f => Relation.EqvGen.trans _ _ _ e f)⟩

abbrev Nonterm (D : Set (O obs)) (i : S) := Quotient (C.equiv D i)

def rule (D : Set (O obs)) (f : TypedOp O B h)
    (x : (j : Fin f.arity) → C.Available (f.arg j))
    (hout : f.eval (fun j => (x j).val) ∈ C.sub f.out) :
    Rule h (C.Nonterm D) where
  op := f
  lhs := Quotient.mk _ ⟨_, hout⟩
  rhs := fun j => Quotient.mk _ (x j)

def reconstruct (D : Set (O obs)) : Grammar h (C.Nonterm D) obs where
  rules := {r | ∃ (f : TypedOp O B h), f ∈ C.funs ∧
    ∃ (x : (j : Fin f.arity) → C.Available (f.arg j)) (hout : _),
      r = C.rule D f x hout}
  initial := {q | ∃ x : C.Available obs, x.val ∈ D ∧ q = Quotient.mk _ x}

theorem dist_equiv {D L : Set (O obs)} (hD : D ⊆ L)
    (hL : (termModel ops obs).Substitutable L) {i : S} {x y : C.Available i}
    (he : (C.equiv D i).r x y) :
    (termModel ops obs).dist L x.val = (termModel ops obs).dist L y.val := by
  change Relation.EqvGen (C.edge D) x y at he
  induction he with
  | rel a b hab =>
    obtain ⟨ht, c, hc, ha, hb⟩ := hab
    exact hL (C.subGen i a.val a.property) (C.subGen i b.val b.property) ht
      ⟨c, ⟨C.conTerm i c hc, hD ha⟩, ⟨C.conTerm i c hc, hD hb⟩⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem derives_sound {D L : Set (O obs)} (hD : D ⊆ L)
    (hL : (termModel ops obs).Substitutable L) {i : S}
    {q : C.Nonterm D i} {y : O i} (d : (C.reconstruct D).Derives i q y) :
    Generated ops i y ∧ ∀ x : C.Available i, Quotient.mk _ x = q →
      (termModel ops obs).dist L y = (termModel ops obs).dist L x.val := by
  induction d with
  | step r hr ys ds ih =>
    obtain ⟨f, hf, xs, hout, rfl⟩ := hr
    have hg (j) := (ih j).1
    refine ⟨.step f (C.funAllowed hf) ys hg, ?_⟩
    intro x hx
    have he (j) : (termModel ops obs).dist L (ys j) =
        (termModel ops obs).dist L (xs j).val := (ih j).2 _ rfl
    have hin : (C.equiv D f.out).r ⟨f.eval (fun j => (xs j).val), hout⟩ x :=
      Quotient.exact hx.symm
    exact (distribution_congruence (C.funAllowed hf) ys
      (fun j => (xs j).val) hg (fun j => C.subGen _ _ (xs j).property) he).trans
        (C.dist_equiv hD hL hin)

theorem soundness {D L : Set (O obs)} (hD : D ⊆ L)
    (hL : (termModel ops obs).Substitutable L) :
    (C.reconstruct D).lang ⊆ L := by
  rintro y ⟨q, ⟨x, hx, rfl⟩, d⟩
  have he := (C.derives_sound hD hL d).2 x rfl
  have hi : id ∈ (termModel ops obs).dist L x.val := ⟨.hole _, hD hx⟩
  exact ((he.symm ▸ hi) : id ∈ (termModel ops obs).dist L y).2

variable {C}
structure Included (C' : Candidates ops obs) : Prop where
  sub : ∀ i, C.sub i ⊆ C'.sub i
  con : ∀ i, C.con i ⊆ C'.con i
  funs : C.funs ⊆ C'.funs

namespace Included

variable {C' : Candidates ops obs} (inc : C.Included C')
variable {D D' : Set (O obs)} (hd : D ⊆ D')

def promote {i : S} (x : C.Available i) : C'.Available i :=
  ⟨x.val, inc.sub i x.property⟩

include hd in
theorem promoted_equiv {i : S} {x y : C.Available i}
    (he : (C.equiv D i).r x y) :
    (C'.equiv D' i).r (inc.promote x) (inc.promote y) := by
  change Relation.EqvGen (C.edge D) x y at he
  induction he with
  | rel x y hxy =>
    obtain ⟨ht, c, hc, hx, hy⟩ := hxy
    exact .rel _ _ ⟨ht, c, inc.con i hc, hd hx, hd hy⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

def mapClass {i : S} : C.Nonterm D i → C'.Nonterm D' i :=
  Quotient.map inc.promote (fun _ _ e => inc.promoted_equiv hd e)

theorem derives_mono {i : S} {q : C.Nonterm D i} {y : O i}
    (d : (C.reconstruct D).Derives i q y) :
    (C'.reconstruct D').Derives i (inc.mapClass hd q) y := by
  induction d with
  | step r hr ys ds ih =>
    obtain ⟨f, hf, xs, hout, rfl⟩ := hr
    let r' := C'.rule D' f (fun j => inc.promote (xs j)) (inc.sub _ hout)
    have hr' : r' ∈ (C'.reconstruct D').rules :=
      ⟨f, inc.funs hf, (fun j => inc.promote (xs j)), inc.sub _ hout, rfl⟩
    exact Grammar.Derives.step (G := C'.reconstruct D') r' hr' ys ih

include inc hd in
theorem monotonicity :
    (C.reconstruct D).lang ⊆ (C'.reconstruct D').lang := by
  rintro y ⟨q, ⟨x, hx, rfl⟩, d⟩
  exact ⟨inc.mapClass hd (Quotient.mk _ x), ⟨inc.promote x, hd hx, rfl⟩,
    inc.derives_mono hd d⟩

end Included

theorem reconstruct_finite (D : Set (O obs)) (hsub : ∀ i, (C.sub i).Finite)
    (hf : C.funs.Finite) :
    (∀ i, Finite (C.Nonterm D i)) ∧
    (C.reconstruct D).rules.Finite ∧ (C.reconstruct D).initial.Finite := by
  classical
  letI : ∀ i, Finite (C.Available i) := hsub
  letI : ∀ i, Fintype (C.Available i) := fun i => Fintype.ofFinite _
  letI : Finite C.funs := hf
  letI : Fintype C.funs := Fintype.ofFinite _
  refine ⟨fun i => inferInstance, ?_, ?_⟩
  · let I (f : C.funs) := {x : (j : Fin f.val.arity) → C.Available (f.val.arg j) //
      f.val.eval (fun j => (x j).val) ∈ C.sub f.val.out}
    letI : ∀ f, Fintype (I f) := fun f => Subtype.fintype _
    let φ : Sigma I → Rule h (C.Nonterm D) :=
      fun q => C.rule D q.1.val q.2.val q.2.property
    refine (Set.finite_range φ).subset ?_
    rintro r ⟨f, hfn, xs, hv, rfl⟩
    exact ⟨⟨⟨f, hfn⟩, ⟨xs, hv⟩⟩, rfl⟩
  · letI : Fintype (C.Nonterm D obs) := Fintype.ofFinite _
    exact Set.toFinite _

theorem reconstruct_uses (D : Set (O obs)) : (C.reconstruct D).Uses ops := by
  intro q hq
  obtain ⟨f, hf, xs, hv, rfl⟩ := hq
  exact C.funAllowed hf

end Candidates

/-- The candidate families arise from monotone covers in the manuscript;
    this interface also allows other monotone choices of covers. -/
structure CoverFamily (ops : Set (TypedOp O B h)) (obs : S) where
  ofSample : Set (O obs) → Candidates ops obs
  mono : ∀ {D D'}, D ⊆ D' → (ofSample D).Included (ofSample D')

theorem reconstruction_sound_mono (F : CoverFamily ops obs) :
    (∀ {D L}, D ⊆ L → (termModel ops obs).Substitutable L →
       ((F.ofSample D).reconstruct D).lang ⊆ L) ∧
    (∀ {D D'}, D ⊆ D' →
       ((F.ofSample D).reconstruct D).lang ⊆ ((F.ofSample D').reconstruct D').lang) := by
  constructor
  · intro D L hs hl
    exact (F.ofSample D).soundness hs hl
  · intro D D' hs
    exact (F.mono hs).monotonicity hs

end P11
