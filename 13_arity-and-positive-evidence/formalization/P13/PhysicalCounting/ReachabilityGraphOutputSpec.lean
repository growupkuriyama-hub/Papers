import P13.PhysicalCounting.ReachabilityGraphDimensions
import P13.PhysicalCounting.ReachabilityDFA

/-! Random access to the desired graph-to-DFA output. The definition
uses one graph edge for a transition and one final flag for a live
state. The physical implementation need never build the DFA table. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.TransitionTape
open DiagnosticColumns

def graphDest {n : ℕ} (e : Fin n→Fin n→Bool) (p a : ℕ) : ℕ :=
  if q : p<n ∧ a<n then if e ⟨p,q.1⟩ ⟨a,q.2⟩ then a else n else n

theorem graphDest_eq_step {n : ℕ} (e : Fin n→Fin n→Bool) (p : Fin (n+1)) (a : Fin n) :
    graphDest e p.val a.val=(step e p a).val := by
  unfold graphDest step
  by_cases hp : p.val<n
  · simp only [hp,a.isLt,and_self,dif_pos]
    have e' : (⟨a.val,a.isLt⟩ : Fin n)=a := Fin.eta _ _
    rw [e']
    cases e ⟨p.val,hp⟩ a <;> rfl
  · simp [hp,sink]

def graphFinal {n : ℕ} (target : Fin n) (p : ℕ) : Bool := decide (p=target.val)

theorem graphFinal_eq {n : ℕ} (target : Fin n) (p : Fin (n+1)) :
    graphFinal target p.val=final target p := by
  unfold graphFinal final
  congr 1
  exact propext ⟨fun h => Fin.ext h,fun h => congrArg (fun v : Fin (n+1) => v.val) h⟩

def graphTransitionBit {n : ℕ} (e : Fin n→Fin n→Bool) (idx : ℕ) : Bool :=
  let row := idx/graphDfaRows n
  let col := (idx%graphDfaRows n)/graphDfaWidth n
  let bit := (idx%graphDfaRows n)%graphDfaWidth n
  (graphDest e row col).testBit bit

def graphDfaDigit {n : ℕ} (e : Fin n→Fin n→Bool) (target : Fin n) (idx : ℕ) : Bool :=
  if idx<graphDfaCells n then graphTransitionBit e idx else graphFinal target (idx-graphDfaCells n)

theorem graph_transition_bit_at {n : ℕ} (e : Fin n→Fin n→Bool) (idx : Fin (graphDfaCells n)) :
    graphTransitionBit e idx.val = raw (table_bit_width_fits (by omega)) (step e) idx := by
  let pa := (finProdFinEquiv (m:=n+1) (n:=graphDfaRows n)).symm idx
  let ab := (finProdFinEquiv (m:=n) (n:=graphDfaWidth n)).symm pa.2
  have hp : pa.1.val=idx.val/graphDfaRows n := by rw [show pa=(_,_) from finProdFinEquiv_symm_apply _]; rfl
  have hr : pa.2.val=idx.val%graphDfaRows n := by rw [show pa=(_,_) from finProdFinEquiv_symm_apply _]; rfl
  have ha : ab.1.val=pa.2.val/graphDfaWidth n := by rw [show ab=(_,_) from finProdFinEquiv_symm_apply _]; rfl
  have hb : ab.2.val=pa.2.val%graphDfaWidth n := by rw [show ab=(_,_) from finProdFinEquiv_symm_apply _]; rfl
  change graphTransitionBit e idx.val=(step e pa.1 ab.1).val.testBit ab.2.val
  unfold graphTransitionBit
  dsimp only
  rw [←hp,←hr,←ha,←hb,graphDest_eq_step]

theorem graph_dfa_digit_payload {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n) :
    List.ofFn (fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val) =
      dfaTransitionPayload (step e) (live start) ++ List.ofFn (final target) := by
  apply List.ext_get
  · simp [graphDfaBits,graphDfaCells,graphDfaRows,graphDfaWidth,dfaTransitionPayload,Nat.add_assoc]
  intro i h1 h2
  change (List.ofFn (fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val))[i]'h1 =
    (dfaTransitionPayload (step e) (live start) ++ List.ofFn (final target))[i]'h2
  rw [List.getElem_ofFn]
  have hT : (dfaTransitionPayload (step e) (live start)).length=graphDfaCells n := by
    simp [dfaTransitionPayload,graphDfaCells,graphDfaRows,graphDfaWidth]
  by_cases h : i<graphDfaCells n
  · have hi : i<(dfaTransitionPayload (step e) (live start)).length := hT.symm ▸ h
    rw [List.getElem_append_left hi]
    simp only [Fin.val_mk,graphDfaDigit,if_pos h]
    simp only [dfaTransitionPayload,List.getElem_ofFn]
    exact graph_transition_bit_at e ⟨i,h⟩
  · have hi : (dfaTransitionPayload (step e) (live start)).length ≤ i := by omega
    rw [List.getElem_append_right hi]
    rw [List.getElem_ofFn]
    simp only [Fin.val_mk,graphDfaDigit,if_neg h,hT]
    exact graphFinal_eq _ ⟨i-graphDfaCells n,by simp [List.length_append,hT] at h2; omega⟩

theorem graph_dfa_encoding_exact {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n) :
    List.ofFn (fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val) ++
      (false::List.replicate (n+1) true)++(false::List.replicate n true)++
      (false::List.replicate (graphDfaWidth n) true)++(false::List.replicate start.val true) =
        encodeDfaSource (step e) (live start) (final target) := by
  rw [graph_dfa_digit_payload e start target]
  simp only [encodeDfaSource,encode_table_footer_prefix,dfaSourceFooter,graphDfaWidth,live]

end P13.Diagnostics.ReachabilityDFA
