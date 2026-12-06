import P10.FlatTrieObserver

namespace P10.Reconstruction

/-- The same register passes serve both the executable learner and its
semantic proof. This avoids a separate simulation of growable arrays. -/
def readUnionClasses {n : Nat} (sub : Vector Nat n) (uf : ValidSizeForest n) : Vector (Fin n) n :=
  let roots := Vector.ofFn (fun i => uf.forest.root i)
  Vector.ofFn (fun i => regRead roots (vectorId sub i))

def certifiedClassTable {n : Nat} (sub buckets : Vector Nat n) : Vector (Fin n) n :=
  readUnionClasses sub (meteredUnionRun (.initial n) (flatBucketEdges sub.toArray buckets.toArray)).1

theorem certifiedClassTable_eq {n : Nat} (sub buckets : Vector Nat n) (i : Fin n) :
    regRead (certifiedClassTable sub buckets) i =
      ((ValidSizeForest.initial n).run (flatBucketEdges sub.toArray buckets.toArray)).forest.root
        (vectorId sub i) := by
  simp [certifiedClassTable,readUnionClasses,regRead,meteredUnionRun_exact]

def runCertifiedFlatLearner {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (r H : Nat) : FlatLearnerOutput n :=
  let w := keyWordWidth H
  let post := runFixedPost F w
  let pre := runFixedPre F post.tables w
  let buckets := runFixedBuckets pre.tables (runObserverValues F observe) w
  let uf := meteredUnionRun (.initial n) (flatBucketEdges post.tables.toArray buckets.tables.toArray)
  let cls := regRead (readUnionClasses post.tables uf.1)
  let visits := List.ofFn (fun i : Fin n => i)
  ⟨visits.filterMap (fun i => if (F.node i).parent.isNone then some (cls i) else none),
    visits.map (fun i => ⟨cls i,(F.node i).symbol,(F.node i).children.map cls⟩),
    visits.map cls,
    post.work + pre.work + buckets.work +
      uf.2 +
      n*(n.log2+3) + 30*(r+1)*n⟩

theorem runFixedPost_cost {n : Nat} (F : FlatForest n) (w r : Nat) (h : F.rankBound r) :
    (runFixedPost F w).work ≤ 3*n*((r+1)*w+1) := by
  unfold runFixedPost
  have hh := runInternPass_cost w (postKey F) (fun s i id => s.set i id)
    ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i)) (r+1)
    (by intro s i _; simpa [postKey] using h i)
  simpa using hh

theorem runFixedPre_cost {n : Nat} (F : FlatForest n) (ids : Vector Nat n) (w r : Nat)
    (h : F.rankBound r) : (runFixedPre F ids w).work ≤ 3*n*((r+3)*w+1) := by
  unfold runFixedPre
  have hh := runInternPass_cost w (preKey F ids) (fun s i id => s.set i id)
    ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i)).reverse (r+3)
    (by
      intro s i _
      unfold preKey
      split
      · simp
      · rename_i p j he
        simp only [List.length_cons,List.length_map,List.length_zipIdx]
        have hb := h p
        omega)
  simpa using hh

theorem runFixedBuckets_cost {n : Nat} (ctx types : Vector Nat n) (w : Nat) :
    (runFixedBuckets ctx types w).work ≤ 3*n*(2*w+1) := by
  unfold runFixedBuckets
  have hh := runInternPass_cost w (fun _ => fixedBucketKey ctx types)
    (fun (s : Vector Nat n) i id => s.set i id)
    ⟨Vector.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i)) 2
    (by intros; simp [fixedBucketKey])
  simpa using hh

theorem runCertifiedFlatLearner_ruleCount {n : Nat} (F : FlatForest n)
    (observe : Nat → List Nat → Nat) (r H : Nat) :
    (runCertifiedFlatLearner F observe r H).rules.length = n := by
  simp [runCertifiedFlatLearner]

theorem runCertifiedFlatLearner_wordWork {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (r H : Nat) (hr : F.rankBound r) (hH : n ≤ H) :
    (runCertifiedFlatLearner F observe r H).wordWork ≤ 100*(r+1)*n*keyWordWidth H := by
  let w := keyWordWidth H
  let post := runFixedPost F w
  let pre := runFixedPre F post.tables w
  let bucket := runFixedBuckets pre.tables (runObserverValues F observe) w
  let edges := flatBucketEdges (n := n) post.tables.toArray bucket.tables.toArray
  have hW : 1 ≤ w := by simp [w,keyWordWidth]
  have hl : n.log2 ≤ w := by
    by_cases hz : n=0
    · simp [hz]
    · exact ((Nat.log2_lt hz).mpr (fits_keyWordWidth hH)).le
  have hsc₁ := runFixedPost_cost F w r hr
  have hsc₂ := runFixedPre_cost F post.tables w r hr
  have hsc₃ := runFixedBuckets_cost pre.tables (runObserverValues F observe) w
  have hgraph : (meteredUnionRun (ValidSizeForest.initial n) edges).2 = n*(2*n.log2+8) := by
    rw [meteredUnionRun_exact]
    simp [edges,flatBucketEdges_length]
  have h₁ : (r+1)*w+1 ≤ (r+2)*w := by
    calc _ ≤ (r+1)*w+w := Nat.add_le_add_left hW _
         _ = _ := by ring
  have h₂ : (r+3)*w+1 ≤ (r+4)*w := by
    calc _ ≤ (r+3)*w+w := Nat.add_le_add_left hW _
         _ = _ := by ring
  have h₃ : 2*w+1 ≤ 3*w := by omega
  have h₄ : 2*n.log2+8 ≤ 10*w := by omega
  have h₅ : n.log2+3 ≤ 4*w := by omega
  have hp := hsc₁.trans (Nat.mul_le_mul_left _ h₁)
  have ht := hsc₂.trans (Nat.mul_le_mul_left _ h₂)
  have hb := hsc₃.trans (Nat.mul_le_mul_left _ h₃)
  change post.work+pre.work+bucket.work+(meteredUnionRun (.initial n) edges).2+n*(n.log2+3)+30*(r+1)*n ≤ _
  rw [hgraph]
  have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hp ht) hb) (Nat.mul_le_mul_left n h₄)) (Nat.mul_le_mul_left n h₅))
      (Nat.mul_le_mul_left (30*(r+1)*n) hW)
  simp only [Nat.mul_one] at hs
  refine hs.trans ?_
  calc
    _ = (36*r+71)*n*w := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right w (Nat.mul_le_mul_right n _)
      omega


theorem runCertifiedFlatLearner_standard_work {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (r c : Nat) (hr : F.rankBound r) :
    (runCertifiedFlatLearner F observe r (n+c)).wordWork ≤
      (100*(1+keyWordWidth c))*(r+1)*n*keyWordWidth n := by
  have h := runCertifiedFlatLearner_wordWork F observe r (n+c) hr (Nat.le_add_right _ _)
  have wpos : 1 ≤ keyWordWidth n := by simp [keyWordWidth]
  have hb := (keyWordWidth_add n c).trans
    (show keyWordWidth n+keyWordWidth c ≤ (1+keyWordWidth c)*keyWordWidth n by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (keyWordWidth c) wpos) _)
  exact h.trans ((Nat.mul_le_mul_left (100*(r+1)*n) hb).trans (by ring_nf; exact le_refl _))

def certifiedClass {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (H : Nat) (i : Fin n) : Fin n :=
  let w := keyWordWidth H
  let sub := (runFixedPost F w).tables
  let ctx := (runFixedPre F sub w).tables
  let buckets := (runFixedBuckets ctx (runObserverValues F observe) w).tables
  regRead (certifiedClassTable sub buckets) i

theorem runCertifiedFlatLearner_classes {n : Nat} (F : FlatForest n)
    (observe : Nat → List Nat → Nat) (r H : Nat) :
    (runCertifiedFlatLearner F observe r H).classOfOccurrence = List.ofFn (certifiedClass F observe H) := by
  simp only [runCertifiedFlatLearner,List.map_ofFn,Function.comp_def]
  rfl

theorem certifiedClass_exact {S : Signature.{0}} {A : Type} {D : List (Term S)}
    (a : Algebra S A) (F : FlatForest n) (label : S.Symbol → Nat)
    (hl : Function.Injective label) (treeId : Term S → Nat) (hid : Function.Injective treeId)
    (observerId : A → Nat) (ho : Function.Injective observerId) (observe : Nat → List Nat → Nat)
    (table : ∀ f (v : Fin (S.arity f) → A),
      observe (label f) (List.ofFn (observerId ∘ v)) = observerId (a.op f v))
    (occ : Fin n → OccurrenceRow D) (cover : Function.Surjective occ) (c : Nat)
    (sub : FlatSubtrees F S label) (order : ∀ i j, j ∈ (F.node i).children → j < i)
    (labels : ∀ i, (F.node i).symbol ≤ c)
    (slots : ∀ i p s, (F.node i).parent = some (p,s) → s ≤ n+c)
    (ctx : FlatContexts F S label treeId (runFixedPost F (keyWordWidth (n+c))).tables)
    (hs : ∀ i, sub.value i = (occ i).val.2) (hc : ∀ i, ctx.value i = (occ i).val.1)
    (typesBounded : ∀ x, observerId x ≤ c) (i j : Fin n) :
    certifiedClass F observe (n+c) i = certifiedClass F observe (n+c) j ↔
      cls a (occ i).subterm = cls a (occ j).subterm := by
  simpa only [certifiedClass,certifiedClassTable_eq] using
    fixedLearner_observed_classes a F label hl treeId hid observerId ho observe table occ cover c
      sub order labels slots ctx hs hc typesBounded i j

end P10.Reconstruction
