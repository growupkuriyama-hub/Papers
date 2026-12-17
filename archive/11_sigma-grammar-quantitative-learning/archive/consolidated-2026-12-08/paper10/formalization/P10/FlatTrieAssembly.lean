import P10.FlatTrieContexts

namespace P10.Reconstruction

def fixedBucketKey {n : Nat} (ctx types : Vector Nat n) (i : Fin n) : List Nat :=
  [regRead ctx i,regRead types i]

def runFixedBuckets {n : Nat} (ctx types : Vector Nat n) (w : Nat) :
    PassResult (Vector Nat n) :=
  runInternPass w (fun (_ : Vector Nat n) => fixedBucketKey ctx types) (fun s i id => s.set i id)
    ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i))

theorem runFixedBuckets_equation {n : Nat} (ctx types : Vector Nat n) (w : Nat) (i : Fin n) :
    (runFixedBuckets ctx types w).registry.dictionary.find
      (packWords w (fixedBucketKey ctx types i)) = some (regRead (runFixedBuckets ctx types w).tables i) := by
  unfold runFixedBuckets
  refine replayInternPass_final_lookup w (fun (_ : Vector Nat n) => fixedBucketKey ctx types)
    (fun s i id => s.set i id) regRead regRead (fun _ _ => False) ?_ ?_ regRead_set_other
    regRead_set_self regRead_set_other _ _ ?_ ?_ i ?_
  · simp
  · intros; rfl
  · exact List.nodup_ofFn.mpr Function.injective_id
  · simp
  · exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem runFixedBuckets_id_lt {n : Nat} (ctx types : Vector Nat n) (w : Nat) (i : Fin n) :
    regRead (runFixedBuckets ctx types w).tables i < n := by
  let key := fun (_ : Vector Nat n) => fixedBucketKey ctx types
  have hV := runInternPass_valid w key (fun s i id => s.set i id)
    ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i))
    KeyInterner.initial_valid
  have he := runFixedBuckets_equation ctx types w i
  have hn : (runFixedBuckets ctx types w).registry.next ≤ n := by
    simpa [KeyInterner.initial] using
      runInternPass_next_bound w key (fun s i id => s.set i id)
        ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i))
  exact (hV.1 _ _ he).trans_le hn

theorem runFixedBuckets_exact {n : Nat} (ctx types : Vector Nat n) (w : Nat) (hw : 0 < w)
    (hc : ∀ i, regRead ctx i < 2^w) (ht : ∀ i, regRead types i < 2^w) (i j : Fin n) :
    regRead (runFixedBuckets ctx types w).tables i = regRead (runFixedBuckets ctx types w).tables j ↔
      regRead ctx i = regRead ctx j ∧ regRead types i = regRead types j := by
  have hi := runFixedBuckets_equation ctx types w i
  have hj := runFixedBuckets_equation ctx types w j
  have hV := runInternPass_valid w (fun (_ : Vector Nat n) => fixedBucketKey ctx types)
    (fun s i id => s.set i id) ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩
    (List.ofFn (fun i : Fin n => i)) KeyInterner.initial_valid
  have fits (i : Fin n) (q : Nat) (hq : q ∈ fixedBucketKey ctx types i) : q<2^w := by
    simp only [fixedBucketKey,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact hc i
    · exact ht i
  constructor
  · intro h
    rw [h] at hi
    have hs := packWords_inj hw (fits i) (fits j) (hV.2 _ _ _ hi hj)
    simpa [fixedBucketKey] using hs
  · rintro ⟨h₁,h₂⟩
    have hs : fixedBucketKey ctx types i = fixedBucketKey ctx types j := by simp [fixedBucketKey,h₁,h₂]
    rw [hs] at hi
    exact Option.some.inj (hi.symm.trans hj)

def vectorId {n : Nat} (x : Vector Nat n) (i : Fin n) : Fin n := fitId i (regRead x i)

theorem vectorId_val {n : Nat} (x : Vector Nat n) (i : Fin n) (hi : regRead x i < n) :
    (vectorId x i).val = regRead x i := by simp [vectorId,fitId,hi]

theorem fitId_toArray {n : Nat} (x : Vector Nat n) (i : Fin n) :
    fitId i (x.toArray[i.val]?.getD 0) = vectorId x i := by
  simp [vectorId,regRead,Array.getElem?_eq_getElem,Vector.getElem_toArray]

/-- Under faithful occurrence metadata and observer values, the
computed numeric tables induce the exact reconstruction classes. -/
theorem fixedTables_computeClasses
    {S : Signature.{0}} {A : Type} {D : List (Term S)}
    (a : Algebra S A) (occ : Fin n → OccurrenceRow D) (cover : Function.Surjective occ)
    (subIds buckets : Vector Nat n)
    (subRange : ∀ i, regRead subIds i < n) (bucketRange : ∀ i, regRead buckets i < n)
    (sameSub : ∀ i j, regRead subIds i = regRead subIds j ↔ (occ i).val.2 = (occ j).val.2)
    (sameBucket : ∀ i j, regRead buckets i = regRead buckets j ↔ (occ i).bucket a = (occ j).bucket a)
    (i j : Fin n) :
    ((ValidSizeForest.initial n).run (flatBucketEdges subIds.toArray buckets.toArray)).forest.root (vectorId subIds i) =
      ((ValidSizeForest.initial n).run (flatBucketEdges subIds.toArray buckets.toArray)).forest.root (vectorId subIds j)
      ↔ cls a (occ i).subterm = cls a (occ j).subterm := by
  classical
  have existsAt (t : Subterms (fun x => x ∈ D)) : ∃ k : Fin n, (occ k).subterm = t := by
    obtain ⟨c,hc⟩ := t.property
    obtain ⟨k,hk⟩ := cover ⟨(c,t.val),(mem_sampleRows D _ _).mpr hc⟩
    exact ⟨k,Subtype.ext (congrArg (fun p : OccurrenceRow D => p.val.2) hk)⟩
  let source (x : Subterms (fun t => t ∈ D)) := Classical.choose (existsAt x)
  have hs x : (occ (source x)).subterm = x := Classical.choose_spec (existsAt x)
  have hv (i j : Fin n) :
      vectorId subIds i = vectorId subIds j ↔ (occ i).subterm = (occ j).subterm := by
    rw [Fin.ext_iff,vectorId_val _ _ (subRange i),vectorId_val _ _ (subRange j)]
    rw [sameSub]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  let em : Subterms (fun t => t ∈ D) ↪ Fin n :=
    ⟨fun x => vectorId subIds (source x),fun {u v} h => by
      have he := (hv _ _).mp h
      rwa [hs,hs] at he⟩
  have hem (k : Fin n) : fitId k (subIds.toArray[k.val]?.getD 0) = em (occ k).subterm := by
    rw [fitId_toArray]
    exact (hv _ _).mpr (hs _).symm
  have hb (i j : Fin n) : fitId i (buckets.toArray[i.val]?.getD 0) =
      fitId j (buckets.toArray[j.val]?.getD 0) ↔ (occ i).bucket a = (occ j).bucket a := by
    rw [fitId_toArray,fitId_toArray,Fin.ext_iff,vectorId_val _ _ (bucketRange i),vectorId_val _ _ (bucketRange j)]
    exact sameBucket i j
  have he := flatClasses_refine a subIds.toArray buckets.toArray occ cover em hem hb
    (occ i).subterm (occ j).subterm
  simpa only [←hem,fitId_toArray] using he


/-- Composition of the fixed-register annotation passes and the verified
forest quotient. The occurrence metadata and observer values describe
the input forest; they are not recomputed by this proof-side specification. -/
theorem fixedLearner_classes {S : Signature.{0}} {A : Type} {D : List (Term S)} (a : Algebra S A)
    (F : FlatForest n) (label : S.Symbol → Nat) (hl : Function.Injective label)
    (treeId : Term S → Nat) (hid : Function.Injective treeId)
    (observerId : A → Nat) (ho : Function.Injective observerId)
    (occ : Fin n → OccurrenceRow D) (cover : Function.Surjective occ) (c : Nat)
    (sub : FlatSubtrees F S label)
    (order : ∀ i j, j ∈ (F.node i).children → j < i)
    (labels : ∀ i, (F.node i).symbol ≤ c)
    (ctx : FlatContexts F S label treeId (runFixedPost F (keyWordWidth (n+c))).tables)
    (hs : ∀ i, sub.value i = (occ i).val.2)
    (hc : ∀ i, ctx.value i = (occ i).val.1)
    (ctxFits : ∀ i v, v ∈ preKey F (runFixedPost F (keyWordWidth (n+c))).tables
      (runFixedPre F (runFixedPost F (keyWordWidth (n+c))).tables (keyWordWidth (n+c))).tables i →
        v < 2^keyWordWidth (n+c))
    (obs : Vector Nat n) (hObs : ∀ i, regRead obs i = observerId ((occ i).val.2.eval a))
    (obsFits : ∀ i, regRead obs i < 2^keyWordWidth (n+c)) (i j : Fin n) :
    let w := keyWordWidth (n+c)
    let u := (runFixedPost F w).tables
    let v := (runFixedPre F u w).tables
    let k := (runFixedBuckets v obs w).tables
    ((ValidSizeForest.initial n).run (flatBucketEdges u.toArray k.toArray)).forest.root (vectorId u i) =
      ((ValidSizeForest.initial n).run (flatBucketEdges u.toArray k.toArray)).forest.root (vectorId u j)
      ↔ cls a (occ i).subterm = cls a (occ j).subterm := by
  dsimp only
  let w := keyWordWidth (n+c)
  let u := (runFixedPost F w).tables
  let v := (runFixedPre F u w).tables
  have hw : 0 < w := by simp [w,keyWordWidth]
  have hCtx (i : Fin n) : regRead v i < 2^w :=
    fits_keyWordWidth ((runFixedPre_id_lt F u w ctx.parentStored i).le.trans (Nat.le_add_right _ _))
  refine fixedTables_computeClasses a occ cover _ _ (runFixedPost_id_lt F w order)
    (runFixedBuckets_id_lt v obs w) ?_ ?_ i j
  · intro x y
    rw [runFixedPost_subtrees sub hl w hw order (runFixedPost_key_fit F c order labels),hs,hs]
  · intro x y
    rw [runFixedBuckets_exact v obs w hw hCtx obsFits,runFixedPre_contexts ctx hl hid w hw ctxFits,
      hc,hc,hObs,hObs]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact Prod.ext h₁ (ho h₂)
    · intro h
      exact ⟨congrArg (@Prod.fst (Context S) A) h,
        congrArg (fun b : Context S × A => observerId b.2) h⟩

end P10.Reconstruction
