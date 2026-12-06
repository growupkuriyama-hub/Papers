import P10.FlatTrieReplay

namespace P10.Reconstruction

private theorem eqvMapAcross {V W : Type} {R : V → V → Prop} {T : W → W → Prop}
    (f : V → W) (h : ∀ x y, R x y → T (f x) (f y)) {x y : V}
    (hxy : Relation.EqvGen R x y) : Relation.EqvGen T (f x) (f y) := by
  induction hxy with
  | rel u v hr => exact .rel _ _ (h u v hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

theorem flatBucketRows_mem {n : Nat} (subIds bucketIds : Array Nat) (b x : Fin n) :
    (b,x) ∈ flatBucketRows subIds bucketIds ↔
      ∃ i : Fin n, fitId i (bucketIds[i.val]?.getD 0) = b ∧
        fitId i (subIds[i.val]?.getD 0) = x := by
  constructor
  · intro h
    obtain ⟨i,_,hp⟩ := List.mem_map.mp h
    exact ⟨i,Prod.mk.inj hp⟩
  · rintro ⟨i,rfl,rfl⟩
    exact List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

/-- Semantic interface of the two numeric annotation passes.
The class phase does not require an identifier for any nonoccurring tree.
The assumptions concern only the actual input occurrences. -/
theorem flatClasses_refine {S : Signature.{0}} {A : Type} {n : Nat} {D : List (Term S)}
    (a : Algebra S A) (subIds bucketIds : Array Nat)
    (occ : Fin n → OccurrenceRow D) (hocc : Function.Surjective occ)
    (encode : Subterms (fun x => x ∈ D) ↪ Fin n)
    (subExact : ∀ i : Fin n, fitId i (subIds[i.val]?.getD 0) = encode (occ i).subterm)
    (bucketExact : ∀ i j : Fin n, fitId i (bucketIds[i.val]?.getD 0) =
      fitId j (bucketIds[j.val]?.getD 0) ↔ (occ i).bucket a = (occ j).bucket a)
    (x y : Subterms (fun t => t ∈ D)) :
    ((ValidSizeForest.initial n).run (flatBucketEdges subIds bucketIds)).forest.root (encode x) =
      ((ValidSizeForest.initial n).run (flatBucketEdges subIds bucketIds)).forest.root (encode y) ↔
    cls a x = cls a y := by
  classical
  rw [flatBucketEdges_classes]
  let R (x y : Fin n) := ∃ b, (b,x) ∈ flatBucketRows subIds bucketIds ∧
    (b,y) ∈ flatBucketRows subIds bucketIds
  change Relation.EqvGen R (encode x) (encode y) ↔ _
  have he {i j : Fin n} (hb : (occ i).bucket a = (occ j).bucket a) :
      Step a (fun t => t ∈ D) (occ i).subterm (occ j).subterm := by
    have hc : (occ i).val.1 = (occ j).val.1 := congrArg (@Prod.fst (Context S) A) hb
    have ht : (occ i).val.2.eval a = (occ j).val.2.eval a := congrArg (@Prod.snd (Context S) A) hb
    exact (step_iff_sampleRows a D _ _).mpr
      ⟨ht,_,(occ i).property,hc.symm ▸ (occ j).property⟩
  constructor
  · intro h
    letI : Nonempty (Subterms (fun t => t ∈ D)) := ⟨x⟩
    let dec := Function.invFun encode
    have hd : Function.LeftInverse dec encode := Function.leftInverse_invFun encode.injective
    have hh (u v : Fin n) (h : R u v) : Step a (fun t => t ∈ D) (dec u) (dec v) := by
      obtain ⟨b,hu,hv⟩ := h
      obtain ⟨i,hi,hu⟩ := (flatBucketRows_mem subIds bucketIds _ _).mp hu
      obtain ⟨j,hj,hv⟩ := (flatBucketRows_mem subIds bucketIds _ _).mp hv
      have hr := he ((bucketExact i j).mp (hi.trans hj.symm))
      rw [←hu,←hv,subExact,subExact,hd,hd]
      exact hr
    have h' : Relation.EqvGen (Step a (fun t => t ∈ D)) x y := by
      have hh' := eqvMapAcross dec hh h
      exact (hd x) ▸ (hd y) ▸ hh'
    exact @Quotient.sound _ (stateSetoid a _) _ _ h'
  · intro h
    have h' : Relation.EqvGen (Step a (fun t => t ∈ D)) x y :=
      @Quotient.exact _ (stateSetoid a _) _ _ h
    apply eqvMapAcross encode _ h'
    intro s t hs
    obtain ⟨hval,c,hs,ht⟩ := (step_iff_sampleRows a D s t).mp hs
    let rs : OccurrenceRow D := ⟨(c,s.val),hs⟩
    let rt : OccurrenceRow D := ⟨(c,t.val),ht⟩
    obtain ⟨i,hi⟩ := hocc rs
    obtain ⟨j,hj⟩ := hocc rt
    have h₁ : (occ i).subterm = s := by rw [hi]; rfl
    have h₂ : (occ j).subterm = t := by rw [hj]; rfl
    have hb := (bucketExact i j).mpr (by rw [hi,hj]; exact Prod.ext rfl hval)
    exact ⟨_,(flatBucketRows_mem _ _ _ _).mpr ⟨i,rfl,(subExact i).trans (congrArg encode h₁)⟩,
      (flatBucketRows_mem _ _ _ _).mpr ⟨j,hb.symm,(subExact j).trans (congrArg encode h₂)⟩⟩

end P10.Reconstruction
