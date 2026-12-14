import P13.PhysicalCounting.FleischerJackSourceRead

/-! A complete literal specification of the four-field source header.
The fourth unary field is parsed before the three-field table footer.
Unlike target tables, the payload also contains a final-state bit vector. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.TransitionTape
open DiagnosticColumns

structure DfaSourceFields where
  table : TableFooter
  start : ℕ
  deriving DecidableEq, Repr

def encodeSourceFields (F : DfaSourceFields) : List Bool :=
  encodeTableFooter F.table ++ false::List.replicate F.start true

def parseSourceFields (x : List Bool) : Option DfaSourceFields := do
  let (s,r) ← peelUnary x.reverse
  let F ← parseTableFooter r.reverse
  return ⟨F,s⟩

private theorem encode_source_reverse (F : DfaSourceFields) :
    (encodeSourceFields F).reverse=unaryFromRight F.start (encodeTableFooter F.table).reverse := by
  simp [encodeSourceFields,unaryFromRight,List.reverse_append,List.reverse_cons,List.append_assoc]

@[simp] theorem parse_encode_source (F : DfaSourceFields) :
    parseSourceFields (encodeSourceFields F)=some F := by
  cases F
  simp [parseSourceFields,encode_source_reverse,parse_table_footer]

theorem parse_source_iff (x : List Bool) (F : DfaSourceFields) :
    parseSourceFields x=some F ↔ encodeSourceFields F=x := by
  refine ⟨?_,fun h => h ▸ parse_encode_source F⟩
  intro hx
  unfold parseSourceFields at hx
  cases he : peelUnary x.reverse with
  | none => simp [he] at hx
  | some p =>
    obtain ⟨s,r⟩ := p
    cases ht : parseTableFooter r.reverse with
    | none => simp [he,ht] at hx
    | some G =>
      have hF : (⟨G,s⟩ : DfaSourceFields)=F := by simpa [he,ht] using hx
      subst F
      apply List.reverse_injective
      simp only [encode_source_reverse,parse_table_footer_canonical ht,List.reverse_reverse]
      exact (peel_unary_decompose he).symm

/-- The first three numeric checks match the writer's canonical header.
The equality leaves exactly one unconstrained bit per source state. -/
def ValidSourceFields (F : DfaSourceFields) : Prop :=
  0<F.table.alphabet ∧ F.start<F.table.states ∧
    F.table.bits=tableBitWidth F.table.states ∧
    F.table.payload.length=F.table.states*(F.table.alphabet*F.table.bits)+F.table.states ∧
    FooterCellsInRange F.table

instance (F : DfaSourceFields) : Decidable (ValidSourceFields F) := by
  unfold ValidSourceFields
  infer_instance

def validateSourceFields (x : List Bool) : Option DfaSourceFields := do
  let F ← parseSourceFields x
  if ValidSourceFields F then some F else none

theorem validate_source_iff (x : List Bool) (F : DfaSourceFields) :
    validateSourceFields x=some F ↔ encodeSourceFields F=x ∧ ValidSourceFields F := by
  constructor
  · intro h
    cases he : parseSourceFields x with
    | none => simp [validateSourceFields,he] at h
    | some G =>
      by_cases hG : ValidSourceFields G
      · have hEq : G=F := by simpa [validateSourceFields,he,hG] using h
        subst G
        exact ⟨(parse_source_iff x F).mp he,hG⟩
      · simp [validateSourceFields,he,hG] at h
  · rintro ⟨he,hF⟩
    simp [validateSourceFields,(parse_source_iff x F).mpr he,hF]

theorem encode_source_fields_dfa {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (final : Fin n→Bool) :
    encodeSourceFields ⟨dfaSourceFooter d q₀ final,q₀.val⟩=encodeDfaSource d q₀ final := rfl

private theorem footer_payload_bit (F : TableFooter) {i : ℕ} (h : i<F.payload.length) :
    streamBit (footerInput F) i=F.payload[i] := by
  have hi : i<(encodeTableFooter F).length := by
    rw [encode_table_footer_prefix]; simp only [List.length_append]; omega
  rw [streamBit,dif_pos hi]
  change (encodeTableFooter F)[i]?.getD false=_
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.getD_some,encode_table_footer_prefix]
  repeat (rw [List.getElem_append_left] <;> try (simp only [List.length_append]; omega))

theorem valid_raw_dfa_source {n m : ℕ} (hm : 0<m) (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) :
    ValidSourceFields ⟨dfaSourceFooter d q₀ final,q₀.val⟩ := by
  change 0<m ∧ q₀.val<n ∧ tableBitWidth n=tableBitWidth n ∧ _ ∧ _
  refine ⟨hm,q₀.isLt,rfl,by simp [dfaSourceFooter,dfaTransitionPayload],?_⟩
  let F := dfaSourceFooter d q₀ final
  have hFit := table_bit_width_fits (Nat.zero_lt_of_lt q₀.isLt)
  intro p a
  change Fin n at p
  change Fin m at a
  change inputBlock (footerInput F) ((p.val*m+a.val)*tableBitWidth n) (tableBitWidth n)<n
  have hVal : inputBlock (footerInput F) ((p.val*m+a.val)*tableBitWidth n) (tableBitWidth n)=(d p a).val := by
    apply input_block_numeric _ _ _ _ ((d p a).isLt.trans_le hFit)
    intro j hj
    let b : Fin (tableBitWidth n) := ⟨j,hj⟩
    let k := address p a b
    change streamBit (footerInput F) ((p.val*m+a.val)*tableBitWidth n+j)=(d p a).val.testBit j
    rw [←(show k.val=(p.val*m+a.val)*tableBitWidth n+j from transition_address_value p a b)]
    have hk : k.val<F.payload.length := by
      simp only [F,dfaSourceFooter,dfaTransitionPayload,List.length_append,List.length_ofFn]
      exact k.isLt.trans_le (Nat.le_add_right ..)
    rw [footer_payload_bit F hk]
    change (dfaTransitionPayload d q₀ ++ List.ofFn final)[k.val]'hk=_
    have hLt : k.val<(dfaTransitionPayload d q₀).length := by simp [dfaTransitionPayload]
    rw [List.getElem_append_left hLt]
    change (List.ofFn (raw hFit d))[k.val]'hLt=_
    rw [List.getElem_ofFn]
    exact raw_address hFit d p a b
  exact hVal.trans_lt (d p a).isLt

theorem source_validator_accepts_dfa {n m : ℕ} (hm : 0<m) (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) :
    validateSourceFields (encodeDfaSource d q₀ final)=some ⟨dfaSourceFooter d q₀ final,q₀.val⟩ :=
  (validate_source_iff _ _).mpr ⟨encode_source_fields_dfa d q₀ final,valid_raw_dfa_source hm d q₀ final⟩

theorem source_validator_decodes_dfa (F : DfaSourceFields) (hv : ValidSourceFields F) :
    ∃ (d : Fin F.table.states→Fin F.table.alphabet→Fin F.table.states)
      (q₀ : Fin F.table.states) (final : Fin F.table.states→Bool),
      encodeSourceFields F=encodeDfaSource d q₀ final := by
  rcases F with ⟨⟨n,m,w,x⟩,s⟩
  obtain ⟨_, hs, hw, hLen, hRange⟩ := hv
  dsimp only at hs hw hLen
  subst w
  let F : TableFooter := ⟨n,m,tableBitWidth n,x⟩
  let q₀ : Fin n := ⟨s,hs⟩
  let d := decodedCells F hRange
  let W := tableBitWidth n
  let final : Fin n→Bool := fun p => x[n*(m*W)+p.val]?.getD false
  refine ⟨d,q₀,final,?_⟩
  have hTransitionLen : (dfaTransitionPayload d q₀).length=n*(m*W) := List.length_ofFn
  have hRaw : x = dfaTransitionPayload d q₀ ++ List.ofFn final := by
    apply List.ext_getElem
    · simpa only [List.length_append,List.length_ofFn,dfaTransitionPayload] using hLen
    · intro i hx hi
      by_cases hPos : i<n*(m*W)
      · let j : Fin (n*(m*W)) := ⟨i,hPos⟩
        let outer := (finProdFinEquiv (m:=n) (n:=m*W)).symm j
        let inner := (finProdFinEquiv (m:=m) (n:=W)).symm outer.2
        let p := outer.1
        let a := inner.1
        let b := inner.2
        have hA : address p a b=j := by
          change finProdFinEquiv (outer.1,finProdFinEquiv (inner.1,inner.2))=j
          have he : finProdFinEquiv (inner.1,inner.2)=outer.2 := by
            rw [Prod.eta]
            exact (finProdFinEquiv (m:=m) (n:=W)).apply_symm_apply outer.2
          rw [he,Prod.eta]
          exact (finProdFinEquiv (m:=n) (n:=m*W)).apply_symm_apply j
        have hIndex : (p.val*m+a.val)*W+b.val=i := by
          rw [←transition_address_value,hA]
        have hBit := (input_block_bit (footerInput F) ((p.val*m+a.val)*W) W b.val b.isLt).symm
        rw [hIndex,footer_payload_bit F hx] at hBit
        have hp' : i<(dfaTransitionPayload d q₀).length := hTransitionLen.symm ▸ hPos
        rw [List.getElem_append_left hp']
        change x[i]'hx=(List.ofFn (raw _ d))[i]'hp'
        rw [List.getElem_ofFn]
        change x[i]'hx=raw _ d j
        rw [←hA,raw_address]
        exact hBit
      · have hOff : i-n*(m*W)<n := by
          have he : x.length=n*(m*W)+n := hLen
          omega
        have hLeft : (dfaTransitionPayload d q₀).length ≤ i := hTransitionLen.symm ▸ Nat.le_of_not_gt hPos
        rw [List.getElem_append_right hLeft,List.getElem_ofFn]
        change x[i]'hx=(x[n*(m*W)+(i-(dfaTransitionPayload d q₀).length)]?).getD false
        rw [hTransitionLen]
        rw [show n*(m*W)+(i-n*(m*W))=i by omega,List.getElem?_eq_getElem hx]
        rfl
  unfold encodeDfaSource encodeSourceFields
  change encodeTableFooter F ++ (false::List.replicate s true)=encodeTableFooter (dfaSourceFooter d q₀ final) ++ (false::List.replicate s true)
  have hF : F=dfaSourceFooter d q₀ final := by
    change (⟨n,m,W,x⟩ : TableFooter)=⟨n,m,W,dfaTransitionPayload d q₀ ++ List.ofFn final⟩
    exact congrArg (fun l => (⟨n,m,W,l⟩ : TableFooter)) hRaw
  exact congrArg (fun B => encodeTableFooter B ++ false::List.replicate s true) hF

theorem source_validator_exact_language (x : List Bool) :
    (validateSourceFields x).isSome ↔
      ∃ (n m : ℕ) (_ : 0<m) (d : Fin n→Fin m→Fin n)
        (q₀ : Fin n) (final : Fin n→Bool), x=encodeDfaSource d q₀ final := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨he,hv⟩ := (validate_source_iff x F).mp hF
    obtain ⟨d,q₀,final,hd⟩ := source_validator_decodes_dfa F hv
    exact ⟨_,_,hv.1,d,q₀,final,he.symm.trans hd⟩
  · rintro ⟨n,m,hm,d,q₀,final,rfl⟩
    simp [source_validator_accepts_dfa hm d q₀ final]

end P13.Diagnostics.Indexed.PhysicalAdapter
