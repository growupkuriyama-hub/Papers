import P13.IntervalMergeNativeRules

/-! The native rule's positive tuple evaluation commutes with both
parent coarsening and the induced child interval projections. -/
namespace P13.IntervalMerge.Native
open P11.FixedTyping P13.MCFG
variable {A : Type*} {r d : ℕ} {fan : Fin r→ℕ}

def indexValue (xs : (j : Fin r) → Tuple A (fan j)) (j : Fin r) (n : ℕ) : Word A :=
  if h : n<fan j then (xs j ⟨n,h⟩).val else 1

theorem encoded_spells (xs : (j : Fin r) → Tuple A (fan j)) (ws : List (Symbol A fan)) :
    rawSpell FreeMonoid.of (indexValue xs) (ws.map encode)=spell xs ws := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    cases a with
    | inl a =>
      change FreeMonoid.of a*rawSpell FreeMonoid.of (indexValue xs) (ws.map encode) =
        FreeMonoid.of a*spell xs ws
      rw [ih]
    | inr v =>
      change indexValue xs v.1 v.2.val * rawSpell FreeMonoid.of (indexValue xs) (ws.map encode) =
        (xs v.1 v.2).val*spell xs ws
      rw [ih,indexValue,dif_pos v.2.isLt]

theorem rawSpell_product (lit : A→Word A) (arg : Fin r→ℕ→Word A)
    (rows : List (List (Atom A (Fin r) ℕ))) :
    rawSpell lit arg rows.flatten=(rows.map (rawSpell lit arg)).prod := by
  induction rows with
  | nil => rfl
  | cons x xs ih => rw [List.flatten_cons,rawSpell_append,ih,List.map_cons,List.prod_cons]

theorem project_map (f : M→N) (ns : List ℕ) (xs : List M) :
    project ns (xs.map f)=(project ns xs).map (List.map f) := by
  induction ns generalizing xs with
  | nil => rfl
  | cons n ns ih => simp only [project,List.map_cons,←List.map_take,←List.map_drop,ih]

theorem indexed_values (xs : (j : Fin r) → Tuple A (fan j)) (j : Fin r) :
    (List.range (fan j)).map (indexValue xs j)=(tupleList (xs j)).map Subtype.val := by
  apply List.ext_getElem
  · simp [tupleList]
  · intro n hn hN
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,tupleList]
    have hn' : n<fan j := by simpa using hn
    rw [indexValue,dif_pos hn']

theorem same_index {M : Type*} {xs ys : List M} (h : xs=ys) {i : ℕ} (hX : i<xs.length)
    (hY : i<ys.length) : xs[i]'hX=ys[i]'hY := by
  subst ys
  rfl

noncomputable def newChildren (u : Rule A d fan) (b : Cuts d) (hd : 0<d)
    (ho : u.Ordered) (hf : ∀ j,0<fan j) (xs : (j : Fin r) → Tuple A (fan j)) :
    (j : Fin r) → Tuple A (childFan u b j) := fun j k =>
  mergeTuple (childCuts u b hd ho hf j) (hf j) (xs j)
    ⟨k.val,(childCuts_fan u b hd ho hf j).symm ▸ k.isLt⟩

theorem merge_values (xs : (j : Fin r) → Tuple A (fan j)) (j : Fin r) (c : Cuts (fan j)) :
    ((chunks c (xs j)).map wordProd) =
      (project (widthOf c) (List.range (fan j))).map (fun ns => (ns.map (indexValue xs j)).prod) := by
  have he : ((chunks c (xs j)).map wordProd)=
      ((chunks c (xs j)).map (List.map Subtype.val)).map List.prod := by
    simp only [List.map_map,Function.comp_def]
    rfl
  rw [he,chunks,←project_map,←indexed_values,project_map (indexValue xs j),List.map_map]
  rfl

theorem child_agreement (u : Rule A d fan) (b : Cuts d) (hd : 0<d)
    (ho : u.Ordered) (hf : ∀ j,0<fan j) (xs : (j : Fin r) → Tuple A (fan j)) :
    Agreement (fun _ => 0) (indexValue xs) (indexValue (newChildren u b hd ho hf xs))
      (runs u b).flatten := by
  intro j k hk
  have hF : k<childFan u b j := hk
  have hG : k<fanOf (childCuts u b hd ho hf j) := (childCuts_fan u b hd ho hf j).symm ▸ hF
  change indexValue (newChildren u b hd ho hf xs) j (0+k)=_
  rw [Nat.zero_add,indexValue,dif_pos hF]
  have hMap := merge_values xs j (childCuts u b hd ho hf j)
  rw [childCuts_spec u b hd ho hf j] at hMap
  have hA : k<((chunks (childCuts u b hd ho hf j) (xs j)).map wordProd).length := by
    rw [List.length_map,chunks_length]
    exact hG
  have hB : k<((runGroups j (runs u b).flatten).map
      (fun ns => (ns.map (indexValue xs j)).prod)).length := by simpa only [List.length_map] using hk
  simpa only [List.getElem_map] using same_index hMap hA hB

theorem native_decode_row (hFan : ∀ j,0<fan j) (xs : (j : Fin r) → Tuple A (fan j))
    (out : List (Atom A (Fin r) ℕ)) (h : ∀ a∈out,valid fan a) :
    spell xs (out.map (decode hFan))=rawSpell FreeMonoid.of (indexValue xs) out := by
  rw [← encoded_spells xs (out.map (decode hFan)),map_encode_decode hFan out h]

theorem rule_evaluation (u : Rule A d fan) (b : Cuts d) (hd : 0<d)
    (ho : u.Ordered) (hf : ∀ j,0<fan j) (xs : (j : Fin r) → Tuple A (fan j)) :
    (nativeRule u b hd ho hf).eval (newChildren u b hd ho hf xs)=mergeTuple b hd (u.eval xs) := by
  let c := newChildren u b hd ho hf xs
  let hF := childFan_pos u b hd ho hf
  have hN := numberRows_evaluate FreeMonoid.of (fun _ => 0) (indexValue xs) (indexValue c)
    (runs u b) (child_agreement u b hd ho hf xs)
  have hV : List.ofFn (fun i => ((nativeRule u b hd ho hf).eval c i).val)=
      (numbered u b).map (rawSpell FreeMonoid.of (indexValue c)) := by
    change List.ofFn (spell c ∘ nativeBody u b hF)=_
    rw [←List.map_ofFn,nativeBody_rows,List.map_map]
    apply List.map_congr_left
    intro row hr
    exact native_decode_row hF c row (fun a ha => numbered_valid u b a (List.mem_flatten.mpr ⟨row,hr,ha⟩))
  have hO : (runs u b).map (runSpell FreeMonoid.of (indexValue xs)) =
      (chunks b (u.eval xs)).map wordProd := by
    have he (p : List (List (Atom A (Fin r) ℕ))) :
        runSpell FreeMonoid.of (indexValue xs) (pack p.flatten)=
          (p.map (rawSpell FreeMonoid.of (indexValue xs))).prod := by
      rw [pack_evaluates,rawSpell_product]
    unfold runs mergeRows chunks tupleList
    simp only [List.map_map,Function.comp_def]
    have source : (inputRows u).map (rawSpell FreeMonoid.of (indexValue xs)) =
        (List.ofFn (u.eval xs)).map Subtype.val := by
      simp only [inputRows,List.map_ofFn,Function.comp_def,encoded_spells,Rule.eval]
    have hh := project_map (rawSpell FreeMonoid.of (indexValue xs)) (widthOf b) (inputRows u)
    have hQ := project_map (fun z : PosWord A => z.val) (widthOf b) (List.ofFn (u.eval xs))
    rw [source] at hh
    have hh1 := congrArg (List.map List.prod) (hh.symm.trans hQ)
    simp only [List.map_map,Function.comp_def] at hh1
    change _ = (project (widthOf b) (List.ofFn (u.eval xs))).map wordProd at hh1
    -- Compare the produced row values with the products of the same input blocks.
    rw [←hh1]
    apply List.map_congr_left
    intro p _
    exact he p
  have he : List.ofFn (fun i => ((nativeRule u b hd ho hf).eval c i).val)=
      List.ofFn (fun i => (mergeTuple b hd (u.eval xs) i).val) := by
    rw [hV,show numbered u b=numberRows (fun _ => 0) (runs u b) from rfl,hN,hO,mergeTuple_words]
  funext i
  apply Subtype.ext
  exact congrFun (List.ofFn_inj.mp he) i

end P13.IntervalMerge.Native
