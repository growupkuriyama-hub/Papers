import P10.WeightedUnionCost

namespace P10.Reconstruction

@[simp] theorem SizeForest.root_of_fixed (F : SizeForest n) (x : Fin n) (h : F.parent x = x) :
    F.root x = x := by
  simpa only [SizeForest.root,Nat.zero_add,SizeForest.walk] using F.walk_eq_of_fixed x 0 h n.log2

theorem SizeForest.root_parent (F : SizeForest n) (x : Fin n) :
    F.root (F.parent x) = F.root x := by
  have hshift (i : Nat) : F.walk (F.parent x) i = F.walk x (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change F.parent (F.walk (F.parent x) i) = F.parent (F.walk x (i+1))
      rw [ih]
  unfold SizeForest.root
  exact (hshift _).trans (F.root_fixed x)

theorem SizeForest.link_root (F : SizeForest n) (small big : Fin n) (hne : small ≠ big)
    (hs : F.parent small = small) (hb : F.parent big = big)
    (hle : F.weight small ≤ F.weight big) (hbd : F.weight small + F.weight big ≤ n)
    (x : Fin n) :
    (F.link small big hne hs hb hle hbd).root x =
      if F.root x = small then big else F.root x := by
  let G := F.link small big hne hs hb hle hbd
  let T (x : Fin n) : Fin n := if F.root x = small then big else F.root x
  have hT (y : Fin n) : T (G.parent y) = T y := by
    change T (Function.update F.parent small big y) = T y
    by_cases hy : y = small
    · subst y
      simp [T,Function.update_self,F.root_of_fixed _ hs,F.root_of_fixed _ hb,hne.symm]
    · rw [Function.update_of_ne hy]
      simp only [T,F.root_parent]
  have hwalk (k : Nat) : T (G.walk x k) = T x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [SizeForest.walk,hT,ih]
  have hfixed (y : Fin n) (hy : G.parent y = y) : T y = y := by
    change Function.update F.parent small big y = y at hy
    have hns : y ≠ small := by
      intro he
      subst y
      exact hne (by simpa using hy.symm)
    rw [Function.update_of_ne hns] at hy
    simp [T,F.root_of_fixed _ hy,hns]
  exact (hfixed _ (G.root_fixed x)).symm.trans (hwalk _)

def SizeForest.component (F : SizeForest n) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => F.root y = x)

@[simp] theorem SizeForest.mem_component (F : SizeForest n) (x y : Fin n) :
    y ∈ F.component x ↔ F.root y = x := by simp [SizeForest.component]

theorem SizeForest.components_disjoint (F : SizeForest n) {x y : Fin n} (h : x ≠ y) :
    Disjoint (F.component x) (F.component y) := by
  rw [Finset.disjoint_left]
  intro z hz hy
  exact h (((F.mem_component _ _).mp hz).symm.trans ((F.mem_component _ _).mp hy))

def SizeForest.Valid (F : SizeForest n) : Prop :=
  ∀ x, F.parent x = x → F.weight x = (F.component x).card

theorem SizeForest.initial_valid (n : Nat) : (SizeForest.initial n).Valid := by
  intro x _
  have h (i : Fin n) : (SizeForest.initial n).root i = i :=
    (SizeForest.initial n).root_of_fixed i rfl
  have he : (SizeForest.initial n).component x = {x} := by ext i; simp [h]
  rw [he]
  rfl

theorem SizeForest.link_valid (F : SizeForest n) (hF : F.Valid)
    (small big : Fin n) (hne : small ≠ big)
    (hs : F.parent small = small) (hb : F.parent big = big)
    (hle : F.weight small ≤ F.weight big) (hbd : F.weight small + F.weight big ≤ n) :
    (F.link small big hne hs hb hle hbd).Valid := by
  intro x hx
  let G := F.link small big hne hs hb hle hbd
  have hg (y) := F.link_root small big hne hs hb hle hbd y
  have hns : x ≠ small := by
    intro he
    subst x
    exact hne (by simpa [SizeForest.link] using hx.symm)
  by_cases hxb : x = big
  · subst x
    have he : G.component big = F.component small ∪ F.component big := by
      ext y
      rw [G.mem_component,Finset.mem_union,F.mem_component,F.mem_component,hg]
      by_cases h : F.root y = small <;> simp [h]
    change Function.update F.weight big (F.weight small + F.weight big) big = (G.component big).card
    rw [Function.update_self,he,Finset.card_union_of_disjoint (F.components_disjoint hne),hF small hs,hF big hb]
  · have he : G.component x = F.component x := by
      ext y
      rw [G.mem_component,F.mem_component,hg]
      by_cases h : F.root y = small
      · simp [h,Ne.symm hxb,Ne.symm hns]
      · simp [h]
    change Function.update F.weight big (F.weight small + F.weight big) x = (G.component x).card
    rw [Function.update_of_ne hxb,he]
    apply hF
    change Function.update F.parent small big x=x at hx
    rwa [Function.update_of_ne hns] at hx

structure ValidSizeForest (n : Nat) where
  forest : SizeForest n
  valid : forest.Valid

def ValidSizeForest.initial (n : Nat) : ValidSizeForest n :=
  ⟨SizeForest.initial n,SizeForest.initial_valid n⟩

def ValidSizeForest.join (V : ValidSizeForest n) (x y : Fin n) : ValidSizeForest n :=
  let F := V.forest
  let u := F.root x
  let v := F.root y
  if he : u = v then V
  else
    let hu := F.root_fixed x
    let hv := F.root_fixed y
    let bound := link_sizes_bounded_by_carrier (F.component u) (F.component v) (F.components_disjoint he)
    have hsize : F.weight u + F.weight v ≤ n := by
      rw [V.valid u hu,V.valid v hv]
      simpa using bound
    if h : F.weight u ≤ F.weight v then
      ⟨F.link u v he hu hv h hsize,F.link_valid V.valid u v he hu hv h hsize⟩
    else
      have h' : F.weight v ≤ F.weight u := Nat.le_of_lt (Nat.lt_of_not_ge h)
      have hb : F.weight v + F.weight u ≤ n := Nat.add_comm _ _ ▸ hsize
      ⟨F.link v u (Ne.symm he) hv hu h' hb,F.link_valid V.valid v u (Ne.symm he) hv hu h' hb⟩


private theorem redirect_eq_iff {B : Type} [DecidableEq B] (a b u v : B) (hne : u ≠ v) :
    (if a=u then v else a) = (if b=u then v else b) ↔
      a=b ∨ (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  by_cases ha : a=u <;> by_cases hb : b=u <;> simp_all [eq_comm]

theorem ValidSizeForest.join_eq_iff (F : ValidSizeForest n) (x y s t : Fin n) :
    (F.join x y).forest.root s = (F.join x y).forest.root t ↔
      F.forest.root s = F.forest.root t ∨
      (F.forest.root s = F.forest.root x ∧ F.forest.root t = F.forest.root y) ∨
      (F.forest.root s = F.forest.root y ∧ F.forest.root t = F.forest.root x) := by
  simp only [ValidSizeForest.join]
  split
  · rename_i he
    constructor
    · exact Or.inl
    · rintro (h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · exact h
      · exact h₁.trans (he.trans h₂.symm)
      · exact h₁.trans (he.symm.trans h₂.symm)
  · rename_i hne
    split
    · simp only [SizeForest.link_root]
      exact redirect_eq_iff _ _ _ _ hne
    · simp only [SizeForest.link_root]
      rw [redirect_eq_iff _ _ _ _ (Ne.symm hne)]
      tauto

private theorem eqvBind {V : Type} {R S : V → V → Prop}
    (h : ∀ x y, R x y → Relation.EqvGen S x y) {x y : V}
    (hxy : Relation.EqvGen R x y) : Relation.EqvGen S x y := by
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

def ValidSizeForest.run (F : ValidSizeForest n) (edges : List (Fin n × Fin n)) : ValidSizeForest n :=
  edges.foldl (fun F xy => F.join xy.1 xy.2) F

theorem ValidSizeForest.run_exact (F : ValidSizeForest n) (edges : List (Fin n × Fin n))
    (s t : Fin n) :
    (F.run edges).forest.root s = (F.run edges).forest.root t ↔
    Relation.EqvGen (fun x y => F.forest.root x = F.forest.root y ∨ (x,y) ∈ edges) s t := by
  induction edges generalizing F s t with
  | nil =>
    constructor
    · intro h
      exact .rel _ _ (Or.inl h)
    · intro h
      induction h with
      | rel _ _ h => exact h.resolve_right List.not_mem_nil
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  | cons e tail ih =>
    obtain ⟨u,v⟩ := e
    let G := F.join u v
    change (G.run tail).forest.root s = (G.run tail).forest.root t ↔ _
    rw [ih]
    constructor
    · apply eqvBind
      intro a b h
      rcases h with hG | ht
      · rcases (F.join_eq_iff u v a b).mp hG with hF | ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact .rel _ _ (Or.inl hF)
        · exact .trans _ _ _ (.rel _ _ (Or.inl ha)) (.trans _ _ _
            (.rel _ _ (Or.inr (List.mem_cons_self))) (.rel _ _ (Or.inl hb.symm)))
        · exact .trans _ _ _ (.rel _ _ (Or.inl ha)) (.trans _ _ _
            (.symm _ _ (.rel _ _ (Or.inr (List.mem_cons_self)))) (.rel _ _ (Or.inl hb.symm)))
      · exact .rel _ _ (Or.inr (List.mem_cons_of_mem _ ht))
    · apply eqvBind
      intro a b h
      rcases h with hF | he
      · exact .rel _ _ (Or.inl ((F.join_eq_iff u v a b).mpr (Or.inl hF)))
      · rcases List.mem_cons.mp he with he | ht
        · have ha := congrArg Prod.fst he
          have hb := congrArg Prod.snd he
          dsimp at ha hb
          subst a b
          exact .rel _ _ (Or.inl ((F.join_eq_iff u v u v).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
        · exact .rel _ _ (Or.inr ht)

theorem initial_run_connectivity (edges : List (Fin n × Fin n)) (s t : Fin n) :
    ((ValidSizeForest.initial n).run edges).forest.root s =
        ((ValidSizeForest.initial n).run edges).forest.root t ↔
      Relation.EqvGen (fun x y => (x,y) ∈ edges) s t := by
  rw [ValidSizeForest.run_exact]
  constructor
  · apply eqvBind
    intro x y h
    rcases h with h | h
    · have he : x = y := by
        change (SizeForest.initial n).root x = (SizeForest.initial n).root y at h
        rwa [SizeForest.root_of_fixed _ x rfl,SizeForest.root_of_fixed _ y rfl] at h
      subst y
      exact .refl _
    · exact .rel _ _ h
  · exact eqvBind (fun x y h => .rel _ _ (Or.inr h))


private theorem eqvMap {V W : Type} {R : V → V → Prop} {T : W → W → Prop}
    (f : V → W) (h : ∀ x y, R x y → T (f x) (f y)) {x y : V}
    (hxy : Relation.EqvGen R x y) : Relation.EqvGen T (f x) (f y) := by
  induction hxy with
  | rel u v hr => exact .rel _ _ (h u v hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

def indexedBucketEdges {S : Signature.{0}} {D : List (Term S)} {n : Nat}
    (id : Subterms (fun x => x ∈ D) ≃ Fin n) (pick : OccurrenceRow D → OccurrenceRow D) :
    List (Fin n × Fin n) :=
  (bucketStarPlan D pick).map (fun pair => (id pair.1,id pair.2))

theorem indexedBucketEdges_length {S : Signature.{0}} {D : List (Term S)} {n : Nat}
    (id : Subterms (fun x => x ∈ D) ≃ Fin n) (pick : OccurrenceRow D → OccurrenceRow D) :
    (indexedBucketEdges id pick).length = (D.map Term.nodes).sum := by
  rw [indexedBucketEdges,List.length_map,bucketStarPlan_length]

theorem indexedBucketEdges_compute_classes {S : Signature.{0}} {A : Type} {D : List (Term S)} {n : Nat}
    (a : Algebra S A) (id : Subterms (fun x => x ∈ D) ≃ Fin n) (pick : OccurrenceRow D → OccurrenceRow D)
    (stable : ∀ p, (pick p).bucket a = p.bucket a)
    (constant : ∀ p q, p.bucket a = q.bucket a → pick p = pick q)
    (x y : Subterms (fun t => t ∈ D)) :
    ((ValidSizeForest.initial n).run (indexedBucketEdges id pick)).forest.root (id x) =
        ((ValidSizeForest.initial n).run (indexedBucketEdges id pick)).forest.root (id y) ↔
      cls a x = cls a y := by
  rw [initial_run_connectivity,←bucketStarPlan_classes a pick stable constant x y]
  constructor
  · intro h
    have hh := eqvMap (R := fun u v => (u,v) ∈ indexedBucketEdges id pick)
      (T := fun u v => (u,v) ∈ bucketStarPlan D pick) id.symm (fun u v hm => ?_) h
    · simpa using hh
    · obtain ⟨⟨u',v'⟩,hm,he⟩ := List.mem_map.mp hm
      rcases Prod.mk.inj he with ⟨he₁,he₂⟩
      simpa [←he₁,←he₂] using hm
  · intro h
    exact eqvMap (R := fun u v => (u,v) ∈ bucketStarPlan D pick)
      (T := fun u v => (u,v) ∈ indexedBucketEdges id pick) id
      (fun _ _ hm => List.mem_map.mpr ⟨_,hm,rfl⟩) h


/-- Parent reads and constant link/size accesses, before the final queries.
By charging two full logarithmic root walks, equal-root edges are covered too. -/
def meteredUnionRun (F : ValidSizeForest n) (edges : List (Fin n × Fin n)) :
    ValidSizeForest n × Nat :=
  edges.foldl (fun st xy => (st.1.join xy.1 xy.2,st.2 + (2*n.log2+8))) (F,0)

theorem meteredUnionRun_acc (F : ValidSizeForest n) (z : Nat)
    (edges : List (Fin n × Fin n)) :
    (edges.foldl (fun st xy => (st.1.join xy.1 xy.2,st.2 + (2*n.log2+8))) (F,z)) =
      (F.run edges,z + edges.length*(2*n.log2+8)) := by
  induction edges generalizing F z with
  | nil => simp [ValidSizeForest.run]
  | cons e tail ih =>
    simp only [List.foldl_cons,ih,ValidSizeForest.run,List.length_cons]
    congr 1
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem meteredUnionRun_exact (F : ValidSizeForest n) (edges : List (Fin n × Fin n)) :
    meteredUnionRun F edges = (F.run edges,edges.length*(2*n.log2+8)) := by
  simpa [meteredUnionRun] using meteredUnionRun_acc F 0 edges

end P10.Reconstruction
