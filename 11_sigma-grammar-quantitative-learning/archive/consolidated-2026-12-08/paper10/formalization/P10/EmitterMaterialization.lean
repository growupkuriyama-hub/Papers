import P10.EmitterFresh

namespace P10.Reconstruction

def OccurrenceEmission.childrenCovered (e : OccurrenceEmission) : Prop :=
  ∀ row ∈ e.rows, ∀ i ∈ row.children, i ∈ e.links.map RawParentLink.child

theorem pushTreeRow_childrenCovered (e : OccurrenceEmission) (f : Nat) (cs : List Nat)
    (h : e.childrenCovered) : (pushTreeRow e f cs).childrenCovered := by
  intro row hr i hi
  change row ∈ ⟨f,cs⟩ :: e.rows at hr
  change i ∈ (cs.zipIdx.foldl _ e.links).map RawParentLink.child
  rw [marks_fold_append,List.map_append,List.map_reverse,List.map_map]
  simp only [Function.comp_def,List.zipIdx_map_fst,List.mem_append,List.mem_reverse]
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Or.inl hi
  · exact Or.inr (h row hr i hi)

theorem emitBatch_childrenCovered (fs : List (OccurrenceEmission → OccurrenceEmission))
    (e : OccurrenceEmission) (h : ∀ f ∈ fs, ∀ s : OccurrenceEmission,
      s.childrenCovered → (f s).childrenCovered) (he : e.childrenCovered) :
    (emitBatch fs e).1.childrenCovered := by
  induction fs generalizing e with
  | nil => exact he
  | cons f fs ih =>
    exact ih (f e) (fun g hm => h g (List.mem_cons_of_mem _ hm)) (h f List.mem_cons_self e he)

theorem emitTerm_childrenCovered {S : Signature.{0}} (label : S.Symbol → Nat) (t : Term S)
    (e : OccurrenceEmission) (he : e.childrenCovered) : (emitTerm label t e).childrenCovered := by
  induction t generalizing e with
  | node f cs ih =>
    rw [emitTerm]
    apply pushTreeRow_childrenCovered
    exact emitBatch_childrenCovered _ e (by
      intro g hg s hs
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact ih j s hs) he

theorem emitForest_childrenBounded {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) :
    let e := emitForest label D
    ∀ row ∈ e.rows, ∀ i ∈ row.children, i < e.next := by
  dsimp only
  let e := emitForest label D
  have h : e.childrenCovered :=
    emitBatch_childrenCovered _ OccurrenceEmission.empty (by
      intro g hg s hs
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
      exact emitTerm_childrenCovered label t s hs) (by simp [OccurrenceEmission.childrenCovered,OccurrenceEmission.empty])
  intro row hr i hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (h row hr i hi)
  obtain ⟨hc,hp⟩ := emitForest_ordered label D l hl
  exact hc.trans hp

theorem optionMapM_exists {X Y : Type} (f : X → Option Y) (xs : List X)
    (h : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ys, xs.mapM f = some ys ∧ ys.length = xs.length ∧
      List.Forall₂ (fun (x : X) (y : Y) => f x = some y) xs ys := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := h x List.mem_cons_self
    obtain ⟨ys,hys,hlen,hrel⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨y::ys,?_,by simp [hlen],.cons hy hrel⟩
    simp [List.mapM_cons,hy,hys]

theorem checkedChildren_values (n : Nat) (xs : List Nat) (ys : List (Fin n))
    (h : xs.mapM (checkedIndex n) = some ys) : ys.map Fin.val = xs := by
  induction xs generalizing ys with
  | nil => cases Option.some.inj h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : checkedIndex n x with
    | none => rw [hx] at h; contradiction
    | some y =>
      cases hs : xs.mapM (checkedIndex n) with
      | none =>
        rw [hx] at h
        change ((xs.mapM (checkedIndex n)).bind fun tail => some (y::tail)) = some ys at h
        rw [hs] at h
        contradiction
      | some tail =>
        rw [hx] at h
        change ((xs.mapM (checkedIndex n)).bind fun tail => some (y::tail)) = some ys at h
        rw [hs] at h
        change some (y::tail) = some ys at h
        rw [← Option.some.inj h]
        have hy : y.val = x := by
          unfold checkedIndex at hx
          split at hx
          · exact congrArg Fin.val (Option.some.inj hx).symm
          · contradiction
        simp [hy,ih tail hs]

theorem toCheckedFlat_fields (e : OccurrenceEmission) (n : Nat) (hsize : e.rows.length = n)
    (hb : ∀ row ∈ e.rows, ∀ i ∈ row.children, i < n)
    (ps : Vector (Option (Fin n × Nat)) n) (hp : rawParents e n = some ps) :
    ∃ F, toCheckedFlat e n = some F ∧
      ∀ i : Fin n,
        let row := e.rows.reverse[i.val]'(by simp [hsize])
        (F.node i).symbol = row.symbol ∧
        (F.node i).children.map Fin.val = row.children ∧
        (F.node i).parent = regRead ps i := by
  let rows := e.rows.reverse.toArray
  have h : rows.size = n := by simp [rows,hsize]
  let g (i : Fin n) : Option (FlatOccurrence n) := do
    let row := rows[i.val]'(by simp [h])
    let children ← row.children.mapM (checkedIndex n)
    pure ⟨row.symbol,children,regRead ps i⟩
  obtain ⟨rs,hrs,hlen,hfields⟩ := optionMapM_exists g (List.ofFn (fun i : Fin n => i)) (by
    intro i _
    let row := rows[i.val]'(by simp [h])
    have hm : row ∈ e.rows := by
      apply List.mem_reverse.mp
      change e.rows.reverse[i.val]'(by simp [hsize]) ∈ e.rows.reverse
      exact List.getElem_mem _
    obtain ⟨xs,hxs,_,_⟩ := optionMapM_exists (checkedIndex n) row.children
      (fun j hj => ⟨⟨j,hb row hm j hj⟩,checkedIndex_of_lt (hb row hm j hj)⟩)
    exact ⟨⟨row.symbol,xs,regRead ps i⟩,by
      change ((row.children.mapM (checkedIndex n)).bind fun cs => some (⟨row.symbol,cs,regRead ps i⟩ : FlatOccurrence n)) = _
      rw [hxs]; rfl⟩)
  have hs : rs.toArray.size = n := by simpa using hlen
  refine ⟨⟨rs.toArray,hs⟩,?_,?_⟩
  · unfold toCheckedFlat
    rw [hp]
    change (if hr : rows.size = n then _ else _) = _
    rw [dif_pos h]
    change (((List.ofFn (fun i : Fin n => i)).mapM g).bind fun xs =>
      if hk : xs.toArray.size = n then some (⟨xs.toArray,hk⟩ : FlatForest n) else none) = _
    rw [hrs]
    change (if hk : rs.toArray.size = n then some (⟨rs.toArray,hk⟩ : FlatForest n) else none) = _
    exact dif_pos hs
  · intro i
    let k := rs[i.val]'(by rw [hlen]; simp)
    have hg : g i = some k := by
      have he := (List.forall₂_iff_get.mp hfields).2 i.val (by simp) (by rw [hlen]; simp)
      simpa only [List.get_eq_getElem,List.getElem_ofFn,id_eq] using he
    let row := rows[i.val]'(by simp [h])
    change ((row.children.mapM (checkedIndex n)).bind fun cs =>
      some (⟨row.symbol,cs,regRead ps i⟩ : FlatOccurrence n)) = some k at hg
    cases hv : row.children.mapM (checkedIndex n) with
    | none => rw [hv] at hg; contradiction
    | some xs =>
      rw [hv] at hg
      change some (⟨row.symbol,xs,regRead ps i⟩ : FlatOccurrence n) = some k at hg
      have hk := Option.some.inj hg
      change k.symbol = row.symbol ∧ k.children.map Fin.val = row.children ∧ k.parent = regRead ps i
      rw [← hk]
      exact ⟨rfl,checkedChildren_values n _ _ hv,rfl⟩

theorem compileFlatSample_total {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) : ∃ F, compileFlatSample label D = some F := by
  let e := emitForest label D
  obtain ⟨ps,hp,_⟩ := emitForest_parents_exact label D
  have hs : e.rows.length = e.next :=
    (emitForest_meter label D).2.1.trans (emitForest_meter label D).1.symm
  obtain ⟨F,hF,_⟩ := toCheckedFlat_fields e e.next hs (emitForest_childrenBounded label D) ps hp
  have q : ∃ F, toCheckedFlat e e.next = some F := ⟨F,hF⟩
  have aux (k m : Nat) (h : k = m) (x : Option (FlatForest k)) (hx : ∃ F, x = some F) :
      ∃ F : FlatForest m, (h ▸ x) = some F := by cases h; exact hx
  exact aux e.next _ (emitForest_meter label D).1 _ q


def OccurrenceEmission.childCount (e : OccurrenceEmission) : Nat :=
  (e.rows.map (fun r => r.children.length)).sum

theorem pushTreeRow_childCount (e : OccurrenceEmission) (f : Nat) (cs : List Nat) :
    (pushTreeRow e f cs).childCount = e.childCount + cs.length := by
  simp [OccurrenceEmission.childCount,pushTreeRow,Nat.add_comm]

theorem emitBatch_balancedFields (fs : List (OccurrenceEmission → OccurrenceEmission))
    (e : OccurrenceEmission)
    (h : ∀ fn ∈ fs, ∀ s : OccurrenceEmission, (fn s).childCount + s.links.length =
      (fn s).links.length + s.childCount) :
    (emitBatch fs e).1.childCount + e.links.length =
      (emitBatch fs e).1.links.length + e.childCount := by
  induction fs generalizing e with
  | nil => simp [emitBatch,Nat.add_comm]
  | cons f fs ih =>
    have h0 := h f List.mem_cons_self e
    have h1 := ih (f e) (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp only [emitBatch]
    omega

theorem emitTerm_balancedFields {S : Signature.{0}} (label : S.Symbol → Nat)
    (t : Term S) (e : OccurrenceEmission) :
    (emitTerm label t e).childCount + e.links.length =
      (emitTerm label t e).links.length + e.childCount := by
  induction t generalizing e with
  | node f cs ih =>
    rw [emitTerm,pushTreeRow_childCount,pushTreeRow_linkCount]
    have h := emitBatch_balancedFields (List.ofFn (fun i => emitTerm label (cs i))) e (by
      intro g hg s
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact ih j s)
    omega

theorem emitForest_childCount {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) :
    (emitForest label D).childCount + D.length = (D.map Term.nodes).sum := by
  have h := emitBatch_balancedFields (D.map (emitTerm label)) OccurrenceEmission.empty (by
    intro g hg s
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
    exact emitTerm_balancedFields label t s)
  have hh : (emitForest label D).childCount = (emitForest label D).links.length := by
    simpa [emitForest,OccurrenceEmission.empty,OccurrenceEmission.childCount] using h
  rw [hh,emitForest_linkCount]

/-- Word-RAM budget for reversal and array construction, parent table
initialization and patches, bounds checks, and reading/writing fields.
A list cell, a single machine-word bounds check, or an indexed RAM
read/write is charged a constant independent of n. -/
def checkedCompilerWork (e : OccurrenceEmission) : Nat :=
  e.work + 20 * e.rows.length + 12 * e.links.length + 12 * e.childCount

theorem compileFlatSample_work {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) :
    checkedCompilerWork (emitForest label D) ≤ 58 * (D.map Term.nodes).sum := by
  have ⟨_,hrows,hwork⟩ := emitForest_meter label D
  have hlink := emitForest_linkCount label D
  have hchild := emitForest_childCount label D
  unfold checkedCompilerWork
  omega

theorem runTreeLearnerChecked_total {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) (observe : Nat → List Nat → Nat) (r c : Nat) :
    ∃ out, runTreeLearnerChecked label D observe r c = some out := by
  obtain ⟨F,hF⟩ := compileFlatSample_total label D
  unfold runTreeLearnerChecked
  rw [hF]
  exact ⟨_,rfl⟩

end P10.Reconstruction
