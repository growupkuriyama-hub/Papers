import P10.OccurrenceRows

namespace P10.Reconstruction

structure ContextFrame (S : Signature.{0}) (B : Type) where
  symbol : S.Symbol
  holeIndex : Fin (S.arity symbol)
  siblings : {j : Fin (S.arity symbol) // j ≠ holeIndex} → B

def contextFrame {S : Signature.{0}} {B : Type} (id : Term S → B)
    (f : S.Symbol) (j : Fin (S.arity f))
    (side : (i : Fin (S.arity f)) → i ≠ j → Term S) : ContextFrame S B :=
  ⟨f,j,fun i => id (side i.val i.property)⟩

theorem step_eq_of_frame_eq {S : Signature.{0}} {B : Type}
    {id : Term S → B} (hid : Function.Injective id)
    {f g : S.Symbol} {i : Fin (S.arity f)} {j : Fin (S.arity g)}
    {x : (k : Fin (S.arity f)) → k ≠ i → Term S}
    {y : (k : Fin (S.arity g)) → k ≠ j → Term S}
    {c d : Context S} (h : contextFrame id f i x = contextFrame id g j y) (hc : c = d) :
    Context.step f i x c = Context.step g j y d := by
  have hf : f = g := congrArg ContextFrame.symbol h
  subst g
  have hh : i = j := by
    injection h with _ hidx
  subst j
  have hs : x = y := by
    injection h with _ _ hs
    have hs' : (contextFrame id f i x).siblings = (contextFrame id f i y).siblings :=
      hs
    funext k hk
    exact hid (congrFun hs' ⟨k,hk⟩)
  subst y d
  rfl

def contextSpine {S : Signature.{0}} {B : Type} (id : Term S → B) :
    Context S → List (ContextFrame S B)
  | .hole => []
  | .step f i sides d => contextFrame id f i sides :: contextSpine id d

theorem contextSpine_injective {S : Signature.{0}} {B : Type} {id : Term S → B}
    (hid : Function.Injective id) : Function.Injective (contextSpine id) := by
  intro x y h
  induction x generalizing y with
  | hole => cases y <;> simp_all [contextSpine]
  | step f i side c ih =>
    cases y with
    | hole => contradiction
    | step g j side' d =>
      have he := List.cons.inj h
      exact step_eq_of_frame_eq hid he.1 (ih he.2)

theorem contextSpine_compose {S : Signature.{0}} {B : Type} (id : Term S → B) (c d : Context S) :
    contextSpine id (c.compose d) = contextSpine id c ++ contextSpine id d := by
  induction c <;> simp_all [Context.compose,contextSpine]

theorem contextSpine_extend {S : Signature.{0}} {B : Type} (id : Term S → B)
    (c : Context S) (f : S.Symbol) (i : Fin (S.arity f))
    (side : (j : Fin (S.arity f)) → j ≠ i → Term S) :
    contextSpine id (c.compose (.step f i side .hole)) =
      contextSpine id c ++ [contextFrame id f i side] := by
  rw [contextSpine_compose]
  rfl

theorem extend_eq_iff_parent_and_frame {S : Signature.{0}} {B : Type} {id : Term S → B}
    (hid : Function.Injective id) (c d : Context S)
    (f g : S.Symbol) (i : Fin (S.arity f)) (j : Fin (S.arity g))
    (v : (k : Fin (S.arity f)) → k ≠ i → Term S)
    (w : (k : Fin (S.arity g)) → k ≠ j → Term S) :
    c.compose (.step f i v .hole) = d.compose (.step g j w .hole) ↔
      c = d ∧ contextFrame id f i v = contextFrame id g j w := by
  constructor
  · intro h
    have hp := congrArg (contextSpine id) h
    rw [contextSpine_extend,contextSpine_extend] at hp
    have hr := congrArg List.reverse hp
    simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
      List.cons.injEq] at hr
    exact ⟨contextSpine_injective hid (List.reverse_injective hr.2),hr.1⟩
  · rintro ⟨rfl,he⟩
    exact congrArg (fun x => c.compose x) (step_eq_of_frame_eq hid he rfl)


abbrev OccurrenceRow {S : Signature.{0}} (D : List (Term S)) :=
  {p : Context S × Term S // p ∈ sampleRows D}

def OccurrenceRow.subterm {S : Signature.{0}} {D : List (Term S)} (p : OccurrenceRow D) :
    Subterms (fun t => t ∈ D) :=
  ⟨p.val.2,⟨p.val.1,(mem_sampleRows D _ _).mp p.property⟩⟩

def OccurrenceRow.bucket {S : Signature.{0}} {A : Type} (a : Algebra S A)
    {D : List (Term S)} (p : OccurrenceRow D) : Context S × A :=
  (p.val.1,p.val.2.eval a)

def BucketStarStep {S : Signature.{0}} {D : List (Term S)}
    (pick : OccurrenceRow D → OccurrenceRow D)
    (t u : Subterms (fun x => x ∈ D)) : Prop :=
  ∃ p, p.subterm = t ∧ (pick p).subterm = u

theorem bucketStarStep_sound {S : Signature.{0}} {A : Type} {D : List (Term S)}
    (a : Algebra S A) (pick : OccurrenceRow D → OccurrenceRow D)
    (stable : ∀ p, (pick p).bucket a = p.bucket a) {t u : Subterms (fun x => x ∈ D)}
    (h : BucketStarStep pick t u) : Step a (fun x => x ∈ D) t u := by
  obtain ⟨p,rfl,rfl⟩ := h
  have he := stable p
  have hc := congrArg (@Prod.fst (Context S) A) he
  change (pick p).val.1 = p.val.1 at hc
  have ht := congrArg (@Prod.snd (Context S) A) he
  change (pick p).val.2.eval a = p.val.2.eval a at ht
  apply (step_iff_sampleRows a D _ _).mpr
  exact ⟨ht.symm,p.val.1,p.property,hc ▸ (pick p).property⟩

theorem bucketStarStep_complete {S : Signature.{0}} {A : Type} {D : List (Term S)}
    (a : Algebra S A) (pick : OccurrenceRow D → OccurrenceRow D)
    (constant : ∀ p q, p.bucket a = q.bucket a → pick p = pick q)
    {t u : Subterms (fun x => x ∈ D)}
    (h : Step a (fun x => x ∈ D) t u) : Relation.EqvGen (BucketStarStep pick) t u := by
  obtain ⟨hv,c,ht,hu⟩ := (step_iff_sampleRows a D _ _).mp h
  let p : OccurrenceRow D := ⟨(c,t.val),ht⟩
  let q : OccurrenceRow D := ⟨(c,u.val),hu⟩
  have he : pick p = pick q := constant p q (Prod.ext rfl hv)
  have h₁ : BucketStarStep pick t (pick p).subterm := ⟨p,rfl,rfl⟩
  have h₂ : BucketStarStep pick u (pick p).subterm := ⟨q,rfl,congrArg OccurrenceRow.subterm he.symm⟩
  exact .trans _ _ _ (.rel _ _ h₁) (.symm _ _ (.rel _ _ h₂))

theorem bucketStar_classes {S : Signature.{0}} {A : Type} {D : List (Term S)}
    (a : Algebra S A) (pick : OccurrenceRow D → OccurrenceRow D)
    (stable : ∀ p, (pick p).bucket a = p.bucket a)
    (constant : ∀ p q, p.bucket a = q.bucket a → pick p = pick q)
    (t u : Subterms (fun x => x ∈ D)) :
    Relation.EqvGen (BucketStarStep pick) t u ↔ cls a t = cls a u := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact step_eq (bucketStarStep_sound a pick stable h)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    change Quotient.mk (stateSetoid a _) t = Quotient.mk (stateSetoid a _) u at h
    have h' : Relation.EqvGen (Step a (fun x => x ∈ D)) t u := Quotient.exact h
    clear h
    induction h' with
    | rel _ _ h => exact bucketStarStep_complete a pick constant h
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂


def subtreeKey {S : Signature.{0}} {B : Type} (id : Term S → B) :
    Term S → Σ f : S.Symbol, Fin (S.arity f) → B
  | .node f cs => ⟨f,id ∘ cs⟩

theorem subtreeKey_injective {S : Signature.{0}} {B : Type} {id : Term S → B}
    (hid : Function.Injective id) : Function.Injective (subtreeKey id) := by
  intro t u h
  cases t with
  | node f cs =>
    cases u with
    | node g ds =>
      have hf : f = g := congrArg Sigma.fst h
      subst g
      have hv : id ∘ cs = id ∘ ds := by
        injection h with _ hv
      exact congrArg (Term.node f) (funext fun i => hid (congrFun hv i))

theorem extend_eq_iff_id_and_frame {S : Signature.{0}} {B C : Type} {id : Term S → B}
    (hid : Function.Injective id) {parentId : Context S → C} (hparent : Function.Injective parentId)
    (c d : Context S) (f g : S.Symbol) (i : Fin (S.arity f)) (j : Fin (S.arity g))
    (v : (k : Fin (S.arity f)) → k ≠ i → Term S)
    (w : (k : Fin (S.arity g)) → k ≠ j → Term S) :
    c.compose (.step f i v .hole) = d.compose (.step g j w .hole) ↔
      (parentId c,contextFrame id f i v) = (parentId d,contextFrame id g j w) := by
  rw [extend_eq_iff_parent_and_frame hid]
  constructor
  · rintro ⟨rfl,h⟩
    exact Prod.ext rfl h
  · intro h
    exact ⟨hparent (congrArg Prod.fst h),congrArg Prod.snd h⟩


def bucketStarPlan {S : Signature.{0}} (D : List (Term S))
    (pick : OccurrenceRow D → OccurrenceRow D) :
    List (Subterms (fun x => x ∈ D) × Subterms (fun x => x ∈ D)) :=
  (sampleRows D).attach.map (fun p => (p.subterm,(pick p).subterm))

theorem bucketStarPlan_length {S : Signature.{0}} (D : List (Term S))
    (pick : OccurrenceRow D → OccurrenceRow D) :
    (bucketStarPlan D pick).length = (D.map Term.nodes).sum := by
  simp [bucketStarPlan,sampleRows_length]

theorem mem_bucketStarPlan {S : Signature.{0}} (D : List (Term S))
    (pick : OccurrenceRow D → OccurrenceRow D) (t u : Subterms (fun x => x ∈ D)) :
    (t,u) ∈ bucketStarPlan D pick ↔ BucketStarStep pick t u := by
  simp [bucketStarPlan,BucketStarStep,Prod.ext_iff]

theorem bucketStarPlan_classes {S : Signature.{0}} {A : Type} {D : List (Term S)}
    (a : Algebra S A) (pick : OccurrenceRow D → OccurrenceRow D)
    (stable : ∀ p, (pick p).bucket a = p.bucket a)
    (constant : ∀ p q, p.bucket a = q.bucket a → pick p = pick q)
    (t u : Subterms (fun x => x ∈ D)) :
    Relation.EqvGen (fun v w => (v,w) ∈ bucketStarPlan D pick) t u ↔ cls a t = cls a u := by
  have h : (fun v w => (v,w) ∈ bucketStarPlan D pick) = BucketStarStep pick :=
    funext fun v => funext fun w => propext (mem_bucketStarPlan D pick v w)
  rw [h]
  exact bucketStar_classes a pick stable constant t u

end P10.Reconstruction
