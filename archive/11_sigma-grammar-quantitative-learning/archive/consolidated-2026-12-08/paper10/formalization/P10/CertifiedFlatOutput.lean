import P10.CertifiedFlatLearner

namespace P10.Reconstruction

theorem runCertifiedFlatLearner_start_iff {n : Nat} (F : FlatForest n)
    (observe : Nat → List Nat → Nat) (r H : Nat) (q : Fin n) :
    q ∈ (runCertifiedFlatLearner F observe r H).starts ↔
      ∃ i, (F.node i).parent = none ∧ certifiedClass F observe H i = q := by
  rw [runCertifiedFlatLearner,List.mem_filterMap]
  simp only [certifiedClass,certifiedClassTable,List.mem_ofFn, id_eq]
  constructor
  · rintro ⟨i,⟨j,rfl⟩,hi⟩
    cases hp : (F.node j).parent with
    | none => exact ⟨j,hp,by simpa [hp] using hi⟩
    | some p => simp [hp] at hi
  · rintro ⟨i,hi,he⟩
    exact ⟨i,⟨i,rfl⟩,by simpa [hi] using he⟩

theorem runCertifiedFlatLearner_rule_iff {n : Nat} (F : FlatForest n)
    (observe : Nat → List Nat → Nat) (r H : Nat) (rule : FlatRule n) :
    rule ∈ (runCertifiedFlatLearner F observe r H).rules ↔
      ∃ i, (⟨certifiedClass F observe H i,(F.node i).symbol,
        (F.node i).children.map (certifiedClass F observe H)⟩ : FlatRule n) = rule := by
  simp only [runCertifiedFlatLearner,List.map_ofFn,Function.comp_def,List.mem_ofFn,
    certifiedClass,certifiedClassTable]
  rfl

/-- A numeric representative decodes to the quotient class of every
occurrence it represents. Unused numeric addresses can decode arbitrarily
and cannot appear in the emitted starts or rules. -/
theorem decodeFlatClasses {S : Signature.{0}} {A : Type} {D : List (Term S)}
    (a : Algebra S A) (occ : Fin n → OccurrenceRow D) (code : Fin n → Fin n)
    (exactClasses : ∀ i j, code i = code j ↔ cls a (occ i).subterm = cls a (occ j).subterm) :
    ∃ decode : Fin n → State a (fun t => t ∈ D),
      ∀ i, decode (code i) = cls a (occ i).subterm := by
  classical
  let decode (k : Fin n) : State a (fun t => t ∈ D) :=
    if h : ∃ i, code i = k then cls a (occ (Classical.choose h)).subterm
    else cls a (occ k).subterm
  refine ⟨decode,fun i => ?_⟩
  have h : ∃ j, code j = code i := ⟨i,rfl⟩
  simpa [decode,h] using (exactClasses _ i).mp (Classical.choose_spec h)

theorem runCertifiedFlatLearner_start_exact {S : Signature.{0}} {A : Type}
    {D : List (Term S)} (a : Algebra S A) (F : FlatForest n)
    (observe : Nat → List Nat → Nat) (r H : Nat)
    (occ : Fin n → OccurrenceRow D) (cover : Function.Surjective occ)
    (root : ∀ i, (F.node i).parent = none ↔ (occ i).val.1 = .hole)
    (decode : Fin n → State a (fun t => t ∈ D))
    (decode_exact : ∀ i, decode (certifiedClass F observe H i) = cls a (occ i).subterm)
    (q : State a (fun t => t ∈ D)) :
    (∃ k ∈ (runCertifiedFlatLearner F observe r H).starts, decode k = q) ↔
      (grammar a (fun t => t ∈ D)).start q := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (runCertifiedFlatLearner_start_iff F observe r H k).mp hk
    have hm := (mem_sampleRows D _ _).mp (occ i).property
    change ((occ i).val.1).fill (occ i).val.2 ∈ D at hm
    rw [(root i).mp hi] at hm
    exact ⟨(occ i).subterm,hm,decode_exact i⟩
  · rintro ⟨t,ht,rfl⟩
    let w : OccurrenceRow D := ⟨(.hole,t.val),(mem_sampleRows D _ _).mpr ht⟩
    obtain ⟨i,hi⟩ := cover w
    refine ⟨certifiedClass F observe H i, (runCertifiedFlatLearner_start_iff F observe r H _).mpr
      ⟨i,(root i).mpr (by rw [hi]),rfl⟩,?_⟩
    rw [decode_exact,hi]
    rfl

theorem runCertifiedFlatLearner_rule_exact {S : Signature.{0}} {A : Type}
    {D : List (Term S)} (a : Algebra S A) (F : FlatForest n)
    (observe : Nat → List Nat → Nat) (r H : Nat) (label : S.Symbol → Nat)
    (hl : Function.Injective label) (sub : FlatSubtrees F S label)
    (occ : Fin n → OccurrenceRow D) (cover : Function.Surjective occ)
    (hs : ∀ i, sub.value i = (occ i).val.2)
    (decode : Fin n → State a (fun t => t ∈ D))
    (decode_exact : ∀ i, decode (certifiedClass F observe H i) = cls a (occ i).subterm)
    (q : State a (fun t => t ∈ D)) (f : S.Symbol)
    (qs : Fin (S.arity f) → State a (fun t => t ∈ D)) :
    (∃ p ∈ (runCertifiedFlatLearner F observe r H).rules,
      decode p.parentClass = q ∧ p.symbol = label f ∧ p.childClasses.map decode = List.ofFn qs) ↔
      (grammar a (fun t => t ∈ D)).rule q f qs := by
  let code := certifiedClass F observe H
  have hnode (i : Fin n) :
      (occ i).val.2 = .node (sub.labelAt i) (fun j => (occ (sub.childAt i j)).val.2) := by
    rw [← hs i,sub.unfoldValue i]
    exact congrArg (Term.node (sub.labelAt i)) (funext fun j => hs (sub.childAt i j))
  have hsupp (i : Fin n) :
      Supported (fun t => t ∈ D) (.node (sub.labelAt i) (fun j => (occ (sub.childAt i j)).val.2)) :=
    hnode i ▸ (occ i).subterm.property
  constructor
  · rintro ⟨p,hp,hq,hf,hqs⟩
    obtain ⟨i,hi⟩ := (runCertifiedFlatLearner_rule_iff F observe r H p).mp hp
    subst p
    change decode (code i) = q at hq
    change (F.node i).symbol = label f at hf
    change ((F.node i).children.map code).map decode = List.ofFn qs at hqs
    rw [sub.symbolStored] at hf
    have he := hl hf
    subst f
    rw [sub.childrenStored,List.map_map,List.map_ofFn] at hqs
    have hfun := List.ofFn_injective hqs
    refine ⟨_,hsupp i,?_,?_⟩
    · rw [← hq,decode_exact]
      exact congrArg (cls a) (Subtype.ext (hnode i))
    · intro j
      have hj := congrFun hfun j
      change decode (code (sub.childAt i j)) = qs j at hj
      rw [decode_exact] at hj
      exact hj.symm
  · rintro ⟨cs,ht,hq,hqs⟩
    obtain ⟨c,hc⟩ := ht
    let w : OccurrenceRow D := ⟨(c,.node f cs),(mem_sampleRows D _ _).mpr hc⟩
    obtain ⟨i,hi⟩ := cover w
    have hval : (occ i).val.2 = .node f cs := by rw [hi]
    have hnd := (hnode i).symm.trans hval
    have hf : sub.labelAt i = f := (Term.node.inj hnd).1
    subst f
    have hchildren : (fun j => (occ (sub.childAt i j)).val.2) = cs :=
      eq_of_heq (Term.node.inj hnd).2
    let p : FlatRule n := ⟨code i,(F.node i).symbol,(F.node i).children.map code⟩
    refine ⟨p,(runCertifiedFlatLearner_rule_iff F observe r H p).mpr ⟨i,rfl⟩,?_,
      sub.symbolStored i,?_⟩
    · change decode (code i) = q
      rw [decode_exact,hq]
      exact congrArg (cls a) (Subtype.ext hval)
    · change ((F.node i).children.map code).map decode = List.ofFn qs
      rw [sub.childrenStored,List.map_map,List.map_ofFn]
      apply congrArg List.ofFn
      funext j
      change decode (code (sub.childAt i j)) = qs j
      rw [decode_exact,hqs]
      exact congrArg (cls a) (Subtype.ext (congrFun hchildren j))

theorem FlatContexts.root_exact {F : FlatForest n} {S : Signature.{0}}
    {label : S.Symbol → Nat} {treeId : Term S → Nat} {ids : Vector Nat n}
    (ctx : FlatContexts F S label treeId ids) (i : Fin n) :
    (F.node i).parent = none ↔ ctx.value i = .hole := by
  have hw := ctx.wordsStored (Vector.replicate n 0) i
  rw [ctx.hasValue i]
  cases ho : ctx.origin i with
  | root =>
    cases hp : (F.node i).parent with
    | none => simp [ContextOrigin.denote]
    | some p => simp [ho,preKey,hp,ContextOrigin.words] at hw
  | branch p f j side =>
    cases hp : (F.node i).parent with
    | none => simp [ho,preKey,hp,ContextOrigin.words,contextWords] at hw
    | some v =>
      simp only [ContextOrigin.denote]
      cases ctx.value p <;> simp [Context.compose]

theorem runCertifiedFlatLearner_output_exact {S : Signature.{0}} {A : Type} {D : List (Term S)}
    (a : Algebra S A) (F : FlatForest n) (label : S.Symbol → Nat)
    (hl : Function.Injective label) (treeId : Term S → Nat) (hid : Function.Injective treeId)
    (observerId : A → Nat) (ho : Function.Injective observerId) (observe : Nat → List Nat → Nat)
    (table : ∀ f (v : Fin (S.arity f) → A),
      observe (label f) (List.ofFn (observerId ∘ v)) = observerId (a.op f v))
    (occ : Fin n → OccurrenceRow D) (cover : Function.Surjective occ) (r c : Nat)
    (sub : FlatSubtrees F S label) (order : ∀ i j, j ∈ (F.node i).children → j < i)
    (labels : ∀ i, (F.node i).symbol ≤ c)
    (slots : ∀ i p s, (F.node i).parent = some (p,s) → s ≤ n+c)
    (ctx : FlatContexts F S label treeId (runFixedPost F (keyWordWidth (n+c))).tables)
    (hs : ∀ i, sub.value i = (occ i).val.2) (hc : ∀ i, ctx.value i = (occ i).val.1)
    (typesBounded : ∀ x, observerId x ≤ c) :
    let out := runCertifiedFlatLearner F observe r (n+c)
    let G := grammar a (fun t => t ∈ D)
    ∃ decode : Fin n → State a (fun t => t ∈ D),
      (∀ i, decode (certifiedClass F observe (n+c) i) = cls a (occ i).subterm) ∧
      (∀ i j, decode (certifiedClass F observe (n+c) i) = decode (certifiedClass F observe (n+c) j) →
        certifiedClass F observe (n+c) i = certifiedClass F observe (n+c) j) ∧
      (∀ q, (∃ k ∈ out.starts, decode k = q) ↔ G.start q) ∧
      (∀ q f (qs : Fin (S.arity f) → State a (fun t => t ∈ D)),
        (∃ p ∈ out.rules, decode p.parentClass = q ∧ p.symbol = label f ∧
          p.childClasses.map decode = List.ofFn qs) ↔ G.rule q f qs) := by
  have hclass := certifiedClass_exact a F label hl treeId hid observerId ho observe table
    occ cover c sub order labels slots ctx hs hc typesBounded
  obtain ⟨decode,hd⟩ := decodeFlatClasses a occ _ hclass
  exact ⟨decode,hd,fun i j h => (hclass i j).mpr ((hd i).symm.trans (h.trans (hd j))),
    runCertifiedFlatLearner_start_exact a F observe r (n+c) occ cover
      (fun i => (ctx.root_exact i).trans (by rw [hc i])) decode hd,
    runCertifiedFlatLearner_rule_exact a F observe r (n+c) label hl sub occ cover hs decode hd⟩

end P10.Reconstruction
