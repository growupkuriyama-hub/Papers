import P10.VerifiedBucketArray

namespace P10.Reconstruction

/-- One occurrence in a postordered input forest; parent addresses are
later than children in a well-formed input. The optional second field of
a parent link is the child position, not an occurrence identifier. -/
structure FlatOccurrence (n : Nat) where
  symbol : Nat
  children : List (Fin n)
  parent : Option (Fin n × Nat)

abbrev FlatForest (n : Nat) := Vector (FlatOccurrence n) n

def FlatForest.node {n : Nat} (F : FlatForest n) (i : Fin n) := F[i.val]

def FlatForest.rankBound {n : Nat} (F : FlatForest n) (r : Nat) : Prop :=
  ∀ i, (F.node i).children.length ≤ r

structure PassResult (S : Type) where
  tables : S
  registry : KeyInterner
  steps : Nat
  work : Nat

/-- Run a list of visits with keys depending on preceding results. Only the
current word key is constructed; the full proof-level context is not used. -/
def runInternPass {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) :
    PassResult S → List I → PassResult S
  | state, [] => state
  | state, i::rest =>
    let keyWords := key state.tables i
    let keyBits := packWords w keyWords
    let ins := state.registry.intern keyBits
    runInternPass w key record
      ⟨record state.tables i ins.2,ins.1,state.steps+1,
        state.work + 1 + keyBits.length + state.registry.internCost keyBits⟩ rest

theorem runInternPass_steps {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) (state : PassResult S) (xs : List I) :
    (runInternPass w key record state xs).steps = state.steps + xs.length := by
  induction xs generalizing state with
  | nil => simp [runInternPass]
  | cons i is ih => rw [runInternPass,ih]; simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem runInternPass_cost {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) (state : PassResult S) (xs : List I) (d : Nat)
    (h : ∀ s i, i ∈ xs → (key s i).length ≤ d) :
    (runInternPass w key record state xs).work ≤ state.work + 3*xs.length*(d*w+1) := by
  induction xs generalizing state with
  | nil => simp [runInternPass]
  | cons i is ih =>
    let ks := packWords w (key state.tables i)
    let r := state.registry.intern ks
    let s' : PassResult S :=
      ⟨record state.tables i r.2,r.1,state.steps+1,state.work+1+ks.length+state.registry.internCost ks⟩
    have hi := ih s' (fun s j hj => h s j (List.mem_cons_of_mem _ hj))
    change (runInternPass w key record s' is).work ≤ _
    have hk : ks.length ≤ d*w := by
      rw [packWords_length]
      exact Nat.mul_le_mul_right _ (h _ _ List.mem_cons_self)
    have hcost := state.registry.internCost_le ks
    have hs' : s'.work ≤ state.work+3*(d*w+1) := by dsimp [s']; omega
    calc
      _ ≤ (state.work+3*(d*w+1)) + 3*is.length*(d*w+1) :=
        hi.trans (Nat.add_le_add_right hs' _)
      _ = _ := by simp only [List.length_cons]; ring

def runPostorder {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat) (w : Nat) :
    PassResult (Array Nat × Array Nat) :=
  runInternPass w
    (fun t i => (F.node i).symbol :: (F.node i).children.map (fun j => t.1[j.val]?.getD 0))
    (fun t i id =>
      (t.1.push id,t.2.push (observe (F.node i).symbol
        ((F.node i).children.map (fun j => t.2[j.val]?.getD 0)))))
    ⟨(#[],#[]),KeyInterner.initial,0,0⟩ (List.ofFn id)

def runPreorder {n : Nat} (F : FlatForest n) (subIds : Array Nat) (w : Nat) :
    PassResult (Array Nat) :=
  runInternPass w
    (fun t i => match (F.node i).parent with
      | none => []
      | some (p,slot) =>
        t[p.val]?.getD 0 :: (F.node p).symbol :: slot ::
          ((F.node p).children.zipIdx.map (fun (j,q) => if q=slot then 0 else subIds[j.val]?.getD 0)))
    (fun t i id => t.setIfInBounds i.val id)
    ⟨Array.replicate n 0,KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i)).reverse

def runBuckets {n : Nat} (obsIds ctxIds : Array Nat) (w : Nat) :
    PassResult (Array Nat) :=
  runInternPass w
    (fun _ i => [ctxIds[i.val]?.getD 0,obsIds[i.val]?.getD 0])
    (fun t _ id => t.push id)
    ⟨#[],KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i))

theorem runPostorder_cost {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (w r : Nat) (h : F.rankBound r) : (runPostorder F observe w).work ≤ 3*n*((r+1)*w+1) := by
  unfold runPostorder
  have hh := runInternPass_cost w
    (fun t i => (F.node i).symbol :: (F.node i).children.map (fun j => t.1[j.val]?.getD 0))
    (fun t i id => (t.1.push id,t.2.push (observe (F.node i).symbol
        ((F.node i).children.map (fun j => t.2[j.val]?.getD 0)))))
    ⟨(#[],#[]),KeyInterner.initial,0,0⟩ (List.ofFn id) (r+1)
    (by intro s i _; simpa using h i)
  simpa using hh

theorem runPreorder_cost {n : Nat} (F : FlatForest n) (ids : Array Nat)
    (w r : Nat) (h : F.rankBound r) : (runPreorder F ids w).work ≤ 3*n*((r+3)*w+1) := by
  unfold runPreorder
  have hh := runInternPass_cost w
    (fun t i => match (F.node i).parent with
      | none => []
      | some (p,slot) => t[p.val]?.getD 0 :: (F.node p).symbol :: slot ::
          ((F.node p).children.zipIdx.map (fun (j,q) => if q=slot then 0 else ids[j.val]?.getD 0)))
    (fun t i id => t.setIfInBounds i.val id) ⟨Array.replicate n 0,KeyInterner.initial,0,0⟩
    (List.ofFn (fun i : Fin n => i)).reverse (r+3)
    (by
      intro t i _
      dsimp only
      split
      · simp
      · rename_i p j he
        simp only [List.length_cons,List.length_map,List.length_zipIdx]
        have hb := h p
        omega)
  simpa using hh

theorem runBuckets_cost (n : Nat) (obsIds ctxIds : Array Nat) (w : Nat) :
    (runBuckets (n := n) obsIds ctxIds w).work ≤ 3*n*(2*w+1) := by
  unfold runBuckets
  have hh := runInternPass_cost w
    (fun (_ : Array Nat) (i : Fin n) => [ctxIds[i.val]?.getD 0,obsIds[i.val]?.getD 0])
    (fun t _ id => t.push id) ⟨#[],KeyInterner.initial,0,0⟩ (List.ofFn (fun i : Fin n => i)) 2
    (by intros; simp)
  simpa using hh


/-- Bounds checks are retained in the reference interpreter. With valid
occurrence addresses and interning from an empty table, all returned IDs
are strictly below the occurrence count. -/
def fitId {n : Nat} (fallback : Fin n) (v : Nat) : Fin n :=
  if h : v < n then ⟨v,h⟩ else fallback

def flatBucketRows {n : Nat} (subIds bucketIds : Array Nat) : List (Fin n × Fin n) :=
  (List.ofFn (fun i : Fin n => i)).map
    (fun i => (fitId i (bucketIds[i.val]?.getD 0),fitId i (subIds[i.val]?.getD 0)))

def flatBucketEdges {n : Nat} (subIds bucketIds : Array Nat) : List (Fin n × Fin n) :=
  representativeEdges (flatBucketRows (n := n) subIds bucketIds)

theorem flatBucketEdges_classes {n : Nat} (subIds bucketIds : Array Nat) (x y : Fin n) :
    ((ValidSizeForest.initial n).run (flatBucketEdges subIds bucketIds)).forest.root x =
      ((ValidSizeForest.initial n).run (flatBucketEdges subIds bucketIds)).forest.root y ↔
    Relation.EqvGen (fun u v => ∃ b, (b,u) ∈ flatBucketRows subIds bucketIds ∧
      (b,v) ∈ flatBucketRows subIds bucketIds) x y := by
  rw [initial_run_connectivity,flatBucketEdges,representativeEdges_closure]

structure FlatRule (n : Nat) where
  parentClass : Fin n
  symbol : Nat
  childClasses : List (Fin n)
deriving Repr

structure FlatLearnerOutput (n : Nat) where
  starts : List (Fin n)
  rules : List (FlatRule n)
  classOfOccurrence : List (Fin n)
  wordWork : Nat
deriving Repr

/-- The deterministic indexed implementation. The return value is a rule
list; duplicates do not affect its grammar or increase the n-rule bound. -/
def runFlatLearner {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (r H : Nat) : FlatLearnerOutput n :=
  let w := keyWordWidth H
  let post := runPostorder F observe w
  let pre := runPreorder F post.tables.1 w
  let bk := runBuckets (n := n) post.tables.2 pre.tables w
  let edges := flatBucketEdges (n := n) post.tables.1 bk.tables
  let result := meteredUnionRun (.initial n) edges
  let roots := Vector.ofFn (fun i => result.1.forest.root i)
  let cls := fun (i : Fin n) => roots[(fitId i (post.tables.1[i.val]?.getD 0)).val]
  let visits := List.ofFn (fun i : Fin n => i)
  ⟨visits.filterMap (fun i => if (F.node i).parent.isNone then some (cls i) else none),
    visits.map (fun i => ⟨cls i,(F.node i).symbol,(F.node i).children.map cls⟩),
    visits.map cls,
    post.work + pre.work + bk.work + result.2 + n*(n.log2+3) + 20*(r+1)*n⟩

theorem runFlatLearner_ruleCount {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (r H : Nat) : (runFlatLearner F observe r H).rules.length = n := by
  simp [runFlatLearner]

theorem flatBucketEdges_length {n : Nat} (subIds bucketIds : Array Nat) :
    (flatBucketEdges (n := n) subIds bucketIds).length = n := by
  simp [flatBucketEdges,representativeEdges,flatBucketRows]

theorem runFlatLearner_wordWork {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (r H : Nat) (hr : F.rankBound r) (hH : n ≤ H) :
    (runFlatLearner F observe r H).wordWork ≤ 100*(r+1)*n*keyWordWidth H := by
  let w := keyWordWidth H
  let post := runPostorder F observe w
  let pre := runPreorder F post.tables.1 w
  let bucket := runBuckets (n := n) post.tables.2 pre.tables w
  let edges := flatBucketEdges (n := n) post.tables.1 bucket.tables
  have hW : 1 ≤ w := by simp [w,keyWordWidth]
  have hl : n.log2 ≤ w := by
    by_cases hz : n=0
    · simp [hz]
    · exact ((Nat.log2_lt hz).mpr (fits_keyWordWidth hH)).le
  have hsc₁ := runPostorder_cost F observe w r hr
  have hsc₂ := runPreorder_cost F post.tables.1 w r hr
  have hsc₃ := runBuckets_cost n post.tables.2 pre.tables w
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
  change post.work+pre.work+bucket.work+(meteredUnionRun (.initial n) edges).2+n*(n.log2+3)+20*(r+1)*n ≤ _
  rw [hgraph]
  have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hp ht) hb) (Nat.mul_le_mul_left n h₄)) (Nat.mul_le_mul_left n h₅))
      (Nat.mul_le_mul_left (20*(r+1)*n) hW)
  simp only [Nat.mul_one] at hs
  refine hs.trans ?_
  calc
    _ = (26*r+61)*n*w := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right w (Nat.mul_le_mul_right n _)
      omega


theorem keyWordWidth_add (n c : Nat) :
    keyWordWidth (n+c) ≤ keyWordWidth n + keyWordWidth c := by
  have hn : n+1 < 2^keyWordWidth n :=
    (Nat.log2_lt (Nat.succ_ne_zero n)).mp (Nat.lt_succ_self _)
  have hc : c+1 < 2^keyWordWidth c :=
    (Nat.log2_lt (Nat.succ_ne_zero c)).mp (Nat.lt_succ_self _)
  have hp : n+c+1 ≤ (n+1)*(c+1) := by
    calc
      _ ≤ n+c+1+n*c := Nat.le_add_right _ _
      _ = _ := by ring
  have hl : (n+c+1) < 2^(keyWordWidth n + keyWordWidth c) := by
    rw [Nat.pow_add]
    exact hp.trans_lt (Nat.mul_lt_mul_of_lt_of_le hn hc.le (by omega))
  have hh := (Nat.log2_lt (Nat.succ_ne_zero (n+c))).mpr hl
  exact hh

theorem runFlatLearner_standard_work {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (r c : Nat) (hr : F.rankBound r) :
    (runFlatLearner F observe r (n+c)).wordWork ≤
      (100*(1+keyWordWidth c))*(r+1)*n*keyWordWidth n := by
  have h := runFlatLearner_wordWork F observe r (n+c) hr (Nat.le_add_right _ _)
  have wpos : 1 ≤ keyWordWidth n := by simp [keyWordWidth]
  have hb := (keyWordWidth_add n c).trans
    (show keyWordWidth n+keyWordWidth c ≤ (1+keyWordWidth c)*keyWordWidth n by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (keyWordWidth c) wpos) _)
  exact h.trans ((Nat.mul_le_mul_left (100*(r+1)*n) hb).trans (by ring_nf; exact le_refl _))

end P10.Reconstruction
