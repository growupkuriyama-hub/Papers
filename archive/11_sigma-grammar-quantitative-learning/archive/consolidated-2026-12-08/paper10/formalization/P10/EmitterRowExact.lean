import P10.EmitterBlocks

namespace P10.Reconstruction
open scoped BigOperators

theorem take_ofFn_cast {X : Type} {n : Nat} (f : Fin n → X) (j : Nat) (h : j ≤ n) :
    (List.ofFn f).take j = List.ofFn (f ∘ Fin.castLE h) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro k hk hk'
    simp

theorem sum_take_ofFn_offsets {n : Nat} (f : Fin n → Nat) (j : Fin n) :
    ((List.ofFn f).take j.val).sum = ∑ i : Fin j.val, f (Fin.castLE j.isLt.le i) := by
  rw [take_ofFn_cast f j.val j.isLt.le,List.sum_ofFn]
  rfl

theorem endAddresses_ofFn {n : Nat} (f : Fin n → Nat) (s : Nat) (j : Fin n) :
    (endAddresses s (List.ofFn f))[j.val]'(by simp [endAddresses_length]) =
      s + ((List.ofFn f).take j.val).sum + f j - 1 := by
  have hj : j.val < (List.ofFn f).length := by simp
  rw [endAddresses_get _ _ _ hj,List.take_succ_eq_append_getElem hj,List.sum_append]
  simp [Nat.add_assoc]

noncomputable def TermPosition.rawRow {S : Signature.{0}} (label : S.Symbol → Nat)
    (t : Term S) (start : Nat) (p : TermPosition t) : RawTreeRow :=
  ⟨match TermPosition.value t p with | .node f _ => label f,
    (TermPosition.directChildren t p).map (fun q => start + (TermPosition.number t q).val)⟩

theorem TermPosition.rawRow_inside {S : Signature.{0}} (label : S.Symbol → Nat)
    {f : S.Symbol} (cs : Fin (S.arity f) → Term S) (s : Nat)
    (j : Fin (S.arity f)) (p : TermPosition (cs j)) :
    rawRow label (.node f cs) s (.inl ⟨j,p⟩) =
      rawRow label (cs j)
        (s + ((List.ofFn (fun i => (cs i).nodes)).take j.val).sum) p := by
  unfold rawRow
  rw [value_inl,directChildren]
  change ({symbol := _, children := ((directChildren (cs j) p).map
    (fun q => (Sum.inl ⟨j,q⟩ : TermPosition (.node f cs)))).map _} : RawTreeRow) = _
  simp only [List.map_map,Function.comp_def,number_child_offset,sum_take_ofFn_offsets,Nat.add_assoc]

theorem TermPosition.rawRow_root {S : Signature.{0}} (label : S.Symbol → Nat)
    {f : S.Symbol} (cs : Fin (S.arity f) → Term S) (s : Nat) :
    rawRow label (.node f cs) s (.inr ()) =
      ⟨label f,endAddresses s (List.ofFn (fun i => (cs i).nodes))⟩ := by
  unfold rawRow
  rw [value_inr,directChildren]
  change ({symbol := label f,children := (List.ofFn (fun j : Fin (S.arity f) =>
      (Sum.inl ⟨j,root (cs j)⟩ : TermPosition (.node f cs)))).map _} : RawTreeRow) = _
  congr 1
  rw [List.map_ofFn]
  apply List.ext_getElem
  · simp [endAddresses_length]
  · intro i hi hj
    have h : i < S.arity f := by simpa only [List.length_ofFn] using hi
    let j : Fin (S.arity f) := ⟨i,h⟩
    change (List.ofFn (fun q : Fin (S.arity f) =>
      s + (number (.node f cs) (.inl ⟨q,root (cs q)⟩)).val))[i]'hi = _
    rw [List.getElem_ofFn]
    change s + (number (.node f cs) (.inl ⟨j,root (cs j)⟩)).val = _
    rw [number_child_offset,endAddresses_ofFn _ s j,sum_take_ofFn_offsets]
    have hr := number_root (cs j)
    omega

theorem emitTerm_row_exact {S : Signature.{0}} (label : S.Symbol → Nat)
    (t : Term S) (p : TermPosition t) (e : OccurrenceEmission) (he : e.rows.length = e.next) :
    (emitTerm label t e).rows.reverse[e.next + (TermPosition.number t p).val]? =
      some (TermPosition.rawRow label t e.next p) := by
  induction t generalizing e with
  | node f cs ih =>
    let D := List.ofFn cs
    let b := emitBatch (D.map (emitTerm label)) e
    have hb : b.1.next + 1 = (emitTerm label (.node f cs) e).next := by
      rw [emitTerm]
      simp [b,D,List.map_ofFn,Function.comp_def,pushTreeRow]
    have hr : b.1.rows.length + 1 = (emitTerm label (.node f cs) e).rows.length := by
      rw [emitTerm]
      simp [b,D,List.map_ofFn,Function.comp_def,pushTreeRow]
    have hbp : RowPrefix b.1 (emitTerm label (.node f cs) e) := by
      rw [emitTerm]
      simpa only [b,D,List.map_ofFn,Function.comp_def] using pushTreeRow_prefix b.1 (label f) b.2
    rcases p with ⟨j,p⟩ | u
    · have hj : j.val < D.length := by simp [D]
      obtain ⟨s,hs,hsl,hp⟩ := emitTerm_locate label D e he j.val hj
      have hD : D[j.val] = cs j := by simp [D]
      rw [hD] at hp
      have hs' : s.next = e.next + ((List.ofFn (fun i => (cs i).nodes)).take j.val).sum := by
        rw [hs,List.map_take,List.map_ofFn]
        rfl
      have key : e.next + (TermPosition.number (.node f cs) (.inl ⟨j,p⟩)).val =
          s.next + (TermPosition.number (cs j) p).val := by
        rw [TermPosition.number_child_offset,hs',sum_take_ofFn_offsets,Nat.add_assoc]
      rw [key,(hp.trans hbp).get _ (by
        rw [(emitTerm_meter label (cs j) s).2.1,hsl]
        exact Nat.add_lt_add_left (TermPosition.number (cs j) p).isLt _)]
      rw [ih j p s hsl,TermPosition.rawRow_inside,hs']
    · cases u
      have hidx : e.next + (TermPosition.number (.node f cs) (.inr ())).val = b.1.rows.length := by
        have hroot := TermPosition.number_root (.node f cs)
        have hterm := (emitTerm_meter label (.node f cs) e).2.1
        change (TermPosition.number (.node f cs) (.inr ())).val + 1 = _ at hroot
        omega
      rw [hidx,TermPosition.rawRow_root]
      have hrows : (emitTerm label (.node f cs) e).rows.reverse =
          b.1.rows.reverse ++ [⟨label f,b.2⟩] := by
        rw [emitTerm]
        simp [b,D,List.map_ofFn,Function.comp_def,pushTreeRow]
      rw [hrows,List.getElem?_append_right (by simp),List.length_reverse,Nat.sub_self]
      have hroot := emitTerm_rootRow label f cs e
      rw [emitTerm] at hroot
      simpa [b,D,List.map_ofFn,Function.comp_def,pushTreeRow] using hroot

theorem forestNumber_offset {S : Signature.{0}} (D : List (Term S)) (p : ForestPosition D) :
    (forestNumber D p).val =
      ((D.take p.1.val).map Term.nodes).sum + (TermPosition.number D[p.1.val] p.2).val := by
  rcases p with ⟨j,p⟩
  unfold forestNumber
  change (@finSigmaFinEquiv _ (fun i : Fin D.length => (D[i.val]).nodes)
      ⟨j,TermPosition.number D[j.val] p⟩).val = _
  rw [finSigmaFinEquiv_apply]
  have h := sum_take_ofFn_offsets (fun i : Fin D.length => D[i.val].nodes) j
  rw [List.ofFn_getElem_eq_map,← List.map_take] at h
  exact congrArg (fun z => z + (TermPosition.number D[j.val] p).val) h.symm

theorem emitForest_row_exact {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) (p : ForestPosition D) :
    (emitForest label D).rows.reverse[(forestNumber D p).val]? =
      some (TermPosition.rawRow label D[p.1.val]
        ((D.take p.1.val).map Term.nodes).sum p.2) := by
  rcases p with ⟨j,p⟩
  obtain ⟨e,he,hrows,hp⟩ := emitTerm_locate label D OccurrenceEmission.empty rfl j.val j.isLt
  simp only [OccurrenceEmission.empty,Nat.zero_add] at he
  rw [forestNumber_offset,← he]
  change (emitBatch (D.map (emitTerm label)) OccurrenceEmission.empty).1.rows.reverse[
    e.next + (TermPosition.number D[j.val] p).val]? = _
  rw [hp.get _ (by
    rw [(emitTerm_meter label D[j.val] e).2.1,hrows]
    exact Nat.add_lt_add_left (TermPosition.number D[j.val] p).isLt _)]
  exact emitTerm_row_exact label D[j.val] p e hrows

end P10.Reconstruction
