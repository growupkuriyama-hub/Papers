import P10.FlatTrieAssembly

namespace P10.Reconstruction

def obsKey {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (values : Vector Nat n) (i : Fin n) : Nat :=
  observe (F.node i).symbol ((F.node i).children.map (regRead values))

def obsPass {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (initial : Vector Nat n) (visits : List (Fin n)) : Vector Nat n :=
  visits.foldl (fun s (i : Fin n) => s.set i (obsKey F observe s i)) initial

theorem obsPass_preserves {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (s : Vector Nat n) (xs : List (Fin n)) (j : Fin n) (hn : j ∉ xs) :
    regRead (obsPass F observe s xs) j = regRead s j := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih =>
    have hi : j ≠ i := fun e => hn (List.mem_cons.mpr (Or.inl e))
    have ht : j ∉ is := fun h => hn (List.mem_cons_of_mem _ h)
    change regRead (obsPass F observe (s.set i (obsKey F observe s i)) is) j = _
    rw [ih _ ht,regRead_set_other]
    exact hi

theorem obsPass_eq_late {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (order : ∀ i j, j ∈ (F.node i).children → j < i)
    (s : Vector Nat n) (xs : List (Fin n))
    (sorted : xs.Pairwise (· < ·)) (i : Fin n) (him : i ∈ xs) :
    regRead (obsPass F observe s xs) i = obsKey F observe (obsPass F observe s xs) i := by
  induction xs generalizing s with
  | nil => exact False.elim (List.not_mem_nil him)
  | cons j js ih =>
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp sorted
    let s' := s.set j (obsKey F observe s j)
    rcases List.mem_cons.mp him with hij | hi
    · subst i
      have hn : j ∉ js := fun hh => lt_irrefl j (hHead _ hh)
      have hroot := obsPass_preserves F observe s' js j hn
      change regRead (obsPass F observe s' js) j = obsKey F observe (obsPass F observe s (j::js)) j
      rw [hroot,regRead_set_self]
      unfold obsKey
      congr 1
      apply List.map_congr_left
      intro k hk
      have hlt := order _ _ hk
      have hnot : k ∉ j::js := by
        intro hm
        rcases List.mem_cons.mp hm with he | ht
        · exact lt_irrefl _ (he ▸ hlt)
        · exact (not_lt_of_ge (hHead _ ht).le) hlt
      exact (obsPass_preserves F observe s (j::js) k hnot).symm
    · exact ih s' hTail hi

def runObserverValues {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat) : Vector Nat n :=
  obsPass F observe (Vector.replicate n 0) (List.ofFn (fun i : Fin n => i))

theorem runObserverValues_equation {n : Nat} (F : FlatForest n) (observe : Nat → List Nat → Nat)
    (order : ∀ i j, j ∈ (F.node i).children → j < i) (i : Fin n) :
    regRead (runObserverValues F observe) i = obsKey F observe (runObserverValues F observe) i := by
  exact obsPass_eq_late F observe order _ _ (List.pairwise_ofFn.mpr (by intros; assumption)) i
    (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem runObserverValues_exact {F : FlatForest n} {S : Signature.{0}} {A : Type}
    {label : S.Symbol → Nat} (a : Algebra S A) (P : FlatSubtrees F S label)
    (encode : A → Nat) (observe : Nat → List Nat → Nat)
    (table : ∀ f (v : Fin (S.arity f) → A),
      observe (label f) (List.ofFn (encode ∘ v)) = encode (a.op f v))
    (order : ∀ i j, j ∈ (F.node i).children → j < i) (i : Fin n) :
    regRead (runObserverValues F observe) i = encode ((P.value i).eval a) := by
  have H (k : Nat) : ∀ i : Fin n, i.val = k →
      regRead (runObserverValues F observe) i = encode ((P.value i).eval a) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      rw [runObserverValues_equation F observe order i,obsKey,P.symbolStored,P.childrenStored,List.map_ofFn]
      have he (j : Fin (S.arity (P.labelAt i))) :
          regRead (runObserverValues F observe) (P.childAt i j) =
            encode ((P.value (P.childAt i j)).eval a) := by
        have hm : P.childAt i j ∈ (F.node i).children := by
          rw [P.childrenStored]
          exact List.mem_ofFn.mpr ⟨j,rfl⟩
        have hlt := order i (P.childAt i j) hm
        change (P.childAt i j).val < i.val at hlt
        exact ih _ (by simpa only [hi] using hlt) _ rfl
      have hfun : regRead (runObserverValues F observe) ∘ P.childAt i =
          encode ∘ (fun j => (P.value (P.childAt i j)).eval a) := funext he
      rw [hfun,table,P.unfoldValue i]
      rfl
  exact H _ i rfl


theorem runFixedPre_key_fit {n : Nat} (F : FlatForest n) (c : Nat)
    (treeIds : Vector Nat n) (treesBounded : ∀ i, regRead treeIds i < n)
    (order : ∀ i p slot, (F.node i).parent = some (p,slot) → i < p)
    (labels : ∀ i, (F.node i).symbol ≤ c)
    (slots : ∀ i p s, (F.node i).parent = some (p,s) → s ≤ n+c)
    (i : Fin n) :
    ∀ v ∈ preKey F treeIds (runFixedPre F treeIds (keyWordWidth (n+c))).tables i,
      v < 2^keyWordWidth (n+c) := by
  intro v hv
  apply fits_keyWordWidth
  unfold preKey at hv
  split at hv
  · exact (List.not_mem_nil hv).elim
  · rename_i p slot he
    simp only [List.mem_cons,List.mem_map] at hv
    rcases hv with rfl | rfl | rfl | ⟨⟨j,k⟩,_,rfl⟩
    · exact (runFixedPre_id_lt F treeIds _ order p).le.trans (Nat.le_add_right _ _)
    · exact (labels p).trans (Nat.le_add_left _ _)
    · exact slots i p _ he
    · by_cases hk : k=slot
      · simp [hk]
      · simpa [hk] using (treesBounded j).le.trans (Nat.le_add_right n c)

theorem fixedLearner_observed_classes {S : Signature.{0}} {A : Type} {D : List (Term S)}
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
    let w := keyWordWidth (n+c)
    let u := (runFixedPost F w).tables
    let v := (runFixedPre F u w).tables
    let k := (runFixedBuckets v (runObserverValues F observe) w).tables
    ((ValidSizeForest.initial n).run (flatBucketEdges u.toArray k.toArray)).forest.root (vectorId u i) =
      ((ValidSizeForest.initial n).run (flatBucketEdges u.toArray k.toArray)).forest.root (vectorId u j)
      ↔ cls a (occ i).subterm = cls a (occ j).subterm := by
  have he (i : Fin n) : regRead (runObserverValues F observe) i = observerId ((occ i).val.2.eval a) := by
    rw [runObserverValues_exact a sub observerId observe table order,hs]
  exact fixedLearner_classes a F label hl treeId hid observerId ho occ cover c sub order labels ctx hs hc
    (runFixedPre_key_fit F c _ (runFixedPost_id_lt F _ order) ctx.parentStored labels slots)
    _ he (fun i => fits_keyWordWidth (by rw [he]; exact (typesBounded _).trans (Nat.le_add_left _ _))) i j

end P10.Reconstruction
