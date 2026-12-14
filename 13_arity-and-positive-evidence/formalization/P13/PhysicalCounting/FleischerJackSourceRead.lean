import P13.PhysicalCounting.DiagnosticStandardMachine
import P13.PhysicalCellLookup

/-! A literal read-only DFA encoding for the printed reduction. Its
two record classes (transition and final flag) reside on the same tape.
The source dimensions, bit width and start state are unary suffixes. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def dfaTransitionPayload {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) : List Bool :=
  List.ofFn (raw (table_bit_width_fits (Nat.zero_lt_of_lt q₀.isLt)) d)

def dfaSourceFooter {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) : TableFooter :=
  ⟨n,m,tableBitWidth n,dfaTransitionPayload d q₀ ++ List.ofFn final⟩

def encodeDfaSource {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) : List Bool :=
  encodeTableFooter (dfaSourceFooter d q₀ final) ++ false::List.replicate q₀.val true

def dfaSourceInput {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :=
  listInput (encodeDfaSource d q₀ final)

theorem dfa_source_layout {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    ∃ suffix, encodeDfaSource d q₀ final= (dfaTransitionPayload d q₀ ++ List.ofFn final) ++ suffix := by
  refine ⟨(false::List.replicate n true)++(false::List.replicate m true)++
    (false::List.replicate (tableBitWidth n) true)++(false::List.replicate q₀.val true),?_⟩
  simp only [encodeDfaSource,encode_table_footer_prefix,dfaSourceFooter,List.append_assoc]

theorem dfa_source_length {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    (encodeDfaSource d q₀ final).length =
      n*(m*tableBitWidth n)+n+n+m+tableBitWidth n+q₀.val+4 := by
  simp only [encodeDfaSource,encode_table_footer_prefix,dfaSourceFooter,dfaTransitionPayload,
    List.length_append,List.length_cons,List.length_replicate,List.length_ofFn]
  omega

theorem dfa_transition_prefix {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    DensePrefix (dfaSourceInput d q₀ final) (tableBitWidth n) d := by
  let F := dfaTransitionPayload d q₀
  let x := encodeDfaSource d q₀ final
  obtain ⟨ss,hCode⟩ := dfa_source_layout d q₀ final
  have hLen : F.length=n*(m*tableBitWidth n) := List.length_ofFn
  have hCode' : x=F++(List.ofFn final++ss) := hCode.trans (List.append_assoc ..)
  have hLe : n*(m*tableBitWidth n)≤x.length := by
    rw [←hLen,hCode',List.length_append]
    omega
  refine ⟨hLe,?_⟩
  intro p a b
  let k := address p a b
  have hk : k.val<F.length := hLen.symm ▸ k.isLt
  have hx : k.val<x.length := hk.trans_le (hLen.symm ▸ hLe)
  have hRaw : x[k.val]?.getD false=(raw (table_bit_width_fits (Nat.zero_lt_of_lt q₀.isLt)) d) k := by
    rw [hCode',List.getElem?_append_left hk,List.getElem?_eq_getElem hk,Option.getD_some]
    change (List.ofFn _)[k.val]'hk=_
    rw [List.getElem_ofFn]
  have hA : k.val=(p.val*m+a.val)*tableBitWidth n+b.val := transition_address_value p a b
  rw [←hA]
  change streamBit (listInput x) k.val=_
  simp only [streamBit,dif_pos hx,listInput,hRaw]
  exact raw_address _ _ p a b

theorem dfa_final_cell {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (p : Fin n) :
    let x := dfaSourceInput d q₀ final
    let pos := n*(m*tableBitWidth n)+p.val
    ∃ h : pos<(encodeDfaSource d q₀ final).length,
      readInput x (⟨pos+1,by omega⟩ : Fin ((encodeDfaSource d q₀ final).length+2))=.bit (final p) := by
  let F := dfaTransitionPayload d q₀
  let x := encodeDfaSource d q₀ final
  let pos := n*(m*tableBitWidth n)+p.val
  have hLen : F.length=n*(m*tableBitWidth n) := List.length_ofFn
  obtain ⟨ss,hCode⟩ := dfa_source_layout d q₀ final
  have hx : x=F++(List.ofFn final++ss) := hCode.trans (List.append_assoc ..)
  have hpos : pos<x.length := by
    have := p.isLt
    rw [hx,List.length_append,List.length_append,List.length_ofFn,hLen]
    dsimp [pos]; omega
  refine ⟨hpos,?_⟩
  have hIndex : pos-F.length=p.val := by rw [hLen]; dsimp [pos]; omega
  have hGet : x[pos]?.getD false=final p := by
    rw [hx,List.getElem?_append_right (show F.length≤pos by rw [hLen]; dsimp [pos]; omega),hIndex]
    have hLt : p.val<(List.ofFn final).length := by rw [List.length_ofFn]; exact p.isLt
    rw [List.getElem?_append_left hLt,List.getElem?_eq_getElem hLt,Option.getD_some,List.getElem_ofFn]
  change readInput (listInput x) (⟨pos+1,by omega⟩ : Fin (x.length+2))=_
  simp [readInput,listInput,show pos+1≤x.length by omega,hGet]

theorem dfa_final_physical_read {C n m : ℕ} (zero addr scratch : Fin C) (hzs : zero≠scratch)
    (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) (p : Fin n)
    (i : Fin ((encodeDfaSource d q₀ final).length+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column zero ws)=0)
    (hAddr : value (column addr ws)=n*(m*tableBitWidth n)+p.val+1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    let pos := n*(m*tableBitWidth n)+p.val
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C))
      (j : Fin ((encodeDfaSource d q₀ final).length+2)),
      j.val=pos+1 ∧ as.length≤4*(C*ws.length)+i.val+7+(pos+2)*(4*(C*ws.length)+3) ∧
      BoundedTrace (lookup zero addr scratch) x (b+1+C*ws.length) (lookupStart addr i (b+1) t) as ∧
      FirstExit (lookup zero addr scratch) x lookupExit (lookupStart addr i (b+1) t) as
        (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (observed (.bit (final p)) j b u)))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+C*ws.length)=marker ∧
      ∀ k,k≠scratch → column k out=column k ws := by
  let x := dfaSourceInput d q₀ final
  let pos := n*(m*tableBitWidth n)+p.val
  obtain ⟨hPos,hBit⟩ := dfa_final_cell d q₀ final p
  let j : Fin ((encodeDfaSource d q₀ final).length+2) := ⟨pos+1,by omega⟩
  have hJ : readInput x j=.bit (final p) := hBit
  obtain ⟨as,u,out,hTime,hTrace,hE,hData,hLen,hKeep,hFrame⟩ :=
    lookup_first zero addr scratch hzs x j i b t ws hZ hAddr hL hRows hR
  rw [hJ] at hE
  refine ⟨as,u,out,j,rfl,hTime,hTrace,hE,hData,hLen, (hFrame b (.inl le_rfl)).trans hL,?_,hKeep⟩
  exact (hFrame (b+1+C*ws.length) (.inr (by omega))).trans hR


theorem dfa_transition_physical_read {C n m : ℕ} (sel : Fin 4↪Fin C) (zero addr scratch : Fin C)
    (hZS : zero≠scratch) (separate : ∀ j,scratch≠sel j)
    (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) (p : Fin n) (a : Fin m)
    (i : Fin ((encodeDfaSource d q₀ final).length+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column zero ws)=0) (hAddr : value (column addr ws)=(p.val*m+a.val)*tableBitWidth n+1)
    (hZero : value (column (sel 0) ws)=0) (hBits : value (column (sel 1) ws)=tableBitWidth n)
    (hOne : value (column (sel 2) ws)=1) (hAcc : value (column (sel 3) ws)=0)
    (hFit : tableBitWidth n<ws.length) (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    let w := tableBitWidth n
    let pos := (p.val*m+a.val)*w
    let cap := b+1+C*ws.length
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C))
      (j : Fin ((encodeDfaSource d q₀ final).length+2)),
      as.length≤4*(C*ws.length)+i.val+7+(pos+2)*(4*(C*ws.length)+3)+3+(3*w+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (cellLookup sel zero addr scratch) x cap
        (mapConfig leftPC (lookupStart addr i (b+1) t)) as ∧
      FirstExit (cellLookup sel zero addr scratch) x cellLookupExit
        (mapConfig leftPC (lookupStart addr i (b+1) t)) as
        (mapConfig rightPC (mapConfig rightPC (driveStart (liftDriver sel blockDriver) 3 j (b+1) u))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (sel 3) out)=(d p a).val ∧
      (∀ k,k≠scratch → k∉Set.range sel → column k out=column k ws) ∧
      column (sel 0) out=column (sel 0) ws ∧
      u b=marker ∧ u cap=marker ∧ j.val=pos+w+1 :=
  physical_prefix_cell_lookup_first sel zero addr scratch hZS separate
    (table_bit_width_fits (Nat.zero_lt_of_lt q₀.isLt)) d (dfaSourceInput d q₀ final)
    (dfa_transition_prefix d q₀ final) p a i b t ws hZ hAddr hZero hBits hOne hAcc hFit hL hRows hR

end P13.Diagnostics.Indexed.PhysicalAdapter
