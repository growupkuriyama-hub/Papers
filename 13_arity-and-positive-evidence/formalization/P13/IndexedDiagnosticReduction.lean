import P13.LogspaceRuntime.CountingUniformController
import P13.LogspaceRuntime.CountingMachineTime
import P13.LogspaceRuntime.LayeredReachability
import Mathlib.Tactic.FinCases

/-! A positive-polarity reduction. Number the finite indexed counting
controller without using a chosen Fintype enumeration, add a clock,
and feed its DAG to the checked ordinal table emitter. This composes
the abstract indexed controllers; it does not claim a compiled
physical virtual-input subroutine. -/
namespace P13.Diagnostics.Indexed

open P11.Complexity.IndexedMachine P11.FixedTyping.LabelledGraph Relation

class OrdinalCode (T : Type*) where
  size : ℕ
  code : T ≃ Fin size

def width (T : Type*) [OrdinalCode T] := OrdinalCode.size T
def number (T : Type*) [OrdinalCode T] : T ≃ Fin (width T) := OrdinalCode.code

instance finCode (n : ℕ) : OrdinalCode (Fin n) := ⟨n,Equiv.refl _⟩

instance boolCode : OrdinalCode Bool :=
  ⟨2,⟨fun x => if x then 1 else 0,fun i => i=1,by intro x; cases x <;> decide,
    by intro i; fin_cases i <;> decide⟩⟩

instance unitCode : OrdinalCode Unit :=
  ⟨1,⟨fun _ => 0,fun _ => (),fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩⟩

instance productCode (X Y : Type*) [OrdinalCode X] [OrdinalCode Y] : OrdinalCode (X×Y) :=
  ⟨width X*width Y,Equiv.prodCongr (number X) (number Y) |>.trans finProdFinEquiv⟩

instance sumCode (X Y : Type*) [OrdinalCode X] [OrdinalCode Y] : OrdinalCode (X⊕Y) :=
  ⟨width X+width Y,Equiv.sumCongr (number X) (number Y) |>.trans finSumFinEquiv⟩

theorem width_eq_card (T : Type*) [OrdinalCode T] [Fintype T] : width T=Fintype.card T := by
  have h := Fintype.card_congr (number T)
  simpa only [Fintype.card_fin] using h.symm

variable {S B : Type*}

def step (c : Code S B Unit) : (S⊕Unit)→B→(S⊕Unit)
  | .inr _,_ => .inr ()
  | .inl s,a => (c s a).getD (.inl s)

private theorem run_sound (c : Code S B Unit) {s : S} {u : Unit} (h : Run c s u) :
    Reach (step c) (.inl s) (.inr ()) := by
  induction h with
  | @halt s a r hr =>
    cases r
    exact ⟨[a],by simp only [step,hr,read_cons,Option.getD_some,read_nil]⟩
  | @step s a t r he _ ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨a::w,by simpa only [read_cons,step,he,Option.getD_some] using hw⟩

theorem run_reach (c : Code S B Unit) (s : S) :
    Run c s () ↔ Reach (step c) (.inl s) (.inr ()) := by
  constructor
  · exact run_sound c
  · rintro ⟨w,hw⟩
    induction w generalizing s with
    | nil => cases hw
    | cons a w ih =>
      rw [read_cons] at hw
      cases h : c s a with
      | none => exact ih _ (by simpa [step,h] using hw)
      | some t =>
        cases t with
        | inl t => exact Run.step h (ih t (by simpa [step,h] using hw))
        | inr b => cases b; exact Run.halt h

variable [OrdinalCode S] [OrdinalCode B]

def codeStep (c : Code S B Unit) (p : Fin (width (S⊕Unit))) (b : Fin (width B)) :
    Fin (width (S⊕Unit)) :=
  number _ (step c ((number _).symm p) ((number _).symm b))

theorem codeStep_read (c : Code S B Unit) (p : S⊕Unit) (w : List B) :
    read (codeStep c) (number _ p) (w.map (number B))=number _ (read (step c) p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    simp only [List.map_cons,read_cons,codeStep,Equiv.symm_apply_apply,ih]

theorem encodedRun (c : Code S B Unit) (p : S) :
    Reach (codeStep c) (number _ (.inl p)) (number _ (.inr ())) ↔ Run c p () := by
  rw [run_reach]
  constructor
  · rintro ⟨w,hw⟩
    let v := w.map (number B).symm
    have hv : v.map (number B)=w := by simp [v,List.map_map,Function.comp_def]
    refine ⟨v,(number (S⊕Unit)).injective ?_⟩
    rwa [←codeStep_read,hv]
  · rintro ⟨w,hw⟩
    exact ⟨w.map (number B),by rw [codeStep_read,hw]⟩

def dagWidth (S : Type*) [OrdinalCode S] := ((width (S⊕Unit)-1)+1)*width (S⊕Unit)

def codeEdge (c : Code S B Unit) : Fin (dagWidth S)→Fin (dagWidth S)→Bool :=
  P11.Complexity.Layered.edgeBit (codeStep c) (width (S⊕Unit)-1)

def beginVertex (p : S) : Fin (dagWidth S) := finProdFinEquiv (0,number _ (.inl p))
def finalVertex (S : Type*) [OrdinalCode S] : Fin (dagWidth S) :=
  finProdFinEquiv (Fin.last (width (S⊕Unit)-1),number _ (.inr ()))

theorem codeDag_exact (c : Code S B Unit) (p : S) :
    ReflTransGen (fun i j => codeEdge c i j=true) (beginVertex p) (finalVertex S) ↔ Run c p () :=
  (P11.Complexity.Layered.encoded_iff (codeStep c) _ _).trans (encodedRun c p)

theorem codeDag_acyclic (c : Code S B Unit) (x : Fin (dagWidth S)) :
    ¬ TransGen (fun p q => codeEdge c p q=true) x x := by
  intro h
  have hStrict {x y : Fin (dagWidth S)} (h : TransGen (fun p q => codeEdge c p q=true) x y) : x.val<y.val := by
    induction h with
    | single h => exact P11.Complexity.Layered.edgeBit_ordered _ _ h
    | tail _ h ih => exact ih.trans (P11.Complexity.Layered.edgeBit_ordered _ _ h)
  exact (Nat.lt_irrefl _) (hStrict h)

open DagReduction.Table

def tableFor (c : Code S B Unit) (p : S) :
    Fin (dagWidth S+2)→Fin ((edgeList (codeEdge c)).length+3)→Fin (dagWidth S+2) :=
  cell (edgesOf (codeEdge c)) (beginVertex p) (finalVertex S)

theorem tableFor_exact (c : Code S B Unit) (p : S) : TableCondition (tableFor c p) ↔ ¬Run c p () :=
  (dag_to_table (codeEdge c) (beginVertex p) (finalVertex S) (codeDag_acyclic c)).symm.trans
    (not_congr (codeDag_exact c p))

open P11.Complexity.WorkTape
open Stream.Machine

def fullControl {q c n : ℕ} (M : Program q c) (cap : ℕ→ℕ) (x : Fin n→Bool) :
    let v := size q n (cap n)
    Code (Layout v (Fin v)) (Choice (Fin c)) Unit :=
  let k := cap n
  let v := size q n k
  let s := first q c n k M
  let z := last q n k
  layoutCode (packedOrdinalStep M x) (ordinalVertex s) s z (v-1) v (packedArcBit M x) (Nat.sub_le v 1)

def fullStart {q c n : ℕ} (M : Program q c) (cap : ℕ→ℕ) :
    let v := size q n (cap n)
    Layout v (Fin v) :=
  let k := cap n
  let v := size q n k
  let s := first q c n k M
  packControl v (Stream.Machine.start v (v-1) (Nat.zero_lt_of_lt s.isLt) (Nat.sub_le v 1))

def positiveTable {q c n : ℕ} (M : Program q c) (cap : ℕ→ℕ) (x : Fin n→Bool) :=
  tableFor (fullControl M cap x) (fullStart (n:=n) M cap)

/-- The ordinary underlying work-tape program accepts exactly when the
computed transformation table satisfies the condition, not its negation. -/
theorem positiveTable_exact {q c n : ℕ} (M : Program q c) (cap : ℕ→ℕ)
    (hs : AcceptingSpace M cap) (x : Fin n→Bool) :
    TableCondition (positiveTable M cap x) ↔ Reach (unboundedStep M x) (unboundedStart M) none := by
  classical
  unfold positiveTable
  rw [tableFor_exact]
  have h := standard_nonacceptance_iff_layout_run M cap hs x
  change Run (fullControl M cap x) (fullStart M cap) () ↔ _ at h
  rw [h]
  exact not_not

theorem dagWidth_bound (S : Type*) [OrdinalCode S] (b : ℕ) (h : width (S⊕Unit)≤2^b) :
    dagWidth S+2≤2^(2*b+2) := by
  let d := width (S⊕Unit)
  have hd : 0<d := Nat.zero_lt_of_lt ((number _ (Sum.inr () : S⊕Unit)).isLt)
  have hs : dagWidth S=d*d := by
    unfold dagWidth
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hd)]
  have h' : d*d≤(2:ℕ)^b*2^b := Nat.mul_le_mul h h
  have hx : 1≤(2:ℕ)^b*2^b := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [hs,pow_add,show 2*b=b+b by omega,pow_add]
  omega

def streamedCell (c : Code S B Unit) (p : S)
    (i : Fin (dagWidth S+2)) (j : Fin ((edgeList (codeEdge c)).length+3)) : Fin (dagWidth S+2) :=
  emitMatrixAt (codeEdge c) (beginVertex p) (finalVertex S)
    (Fin.cast (by rw [count_matrix]) (finProdFinEquiv (i,j)))

theorem streamedCell_exact (c : Code S B Unit) (p : S)
    (i : Fin (dagWidth S+2)) (j : Fin ((edgeList (codeEdge c)).length+3)) :
    streamedCell c p i j=tableFor c p i j :=
  emitMatrixAt_cell _ _ _ _ _

theorem streamedRegisters (c : Code S B Unit) (b : ℕ) (h : width (S⊕Unit)≤2^b) :
    Fintype.card (MatrixEmitterRegisters (dagWidth S) (edgeList (codeEdge c)).length)≤
      2^(26*(2*b+2)+3) :=
  matrix_emit_bits _ (dagWidth_bound S b h)

theorem positive_width (q c n a z : ℕ) :
    let cap := logarithmicCut a z
    let w := size q n (cap n)
    let L := Layout w (Fin w)
    let b := (13*(2*a+1))*inputBits n+(14*(q+c+1)+26*(z+1)+45)
    width (L⊕Unit)≤2^(b+1) := by
  dsimp only
  let w := size q n (logarithmicCut a z n)
  let L := Layout w (Fin w)
  let b := (13*(2*a+1))*inputBits n+(14*(q+c+1)+26*(z+1)+45)
  have h := uniform_counting_controller_bits q c n a z
  change Fintype.card (L×Choice (Fin c))≤2^b at h
  have hone : 1≤Fintype.card (Choice (Fin c)) :=
    Fintype.card_pos_iff.mpr ⟨Sum.inl false⟩
  have hL : Fintype.card L≤2^b := by
    have hB : Fintype.card L≤Fintype.card (L×Choice (Fin c)) := by
      rw [Fintype.card_prod]
      exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hone)
    exact hB.trans h
  rw [width_eq_card,Fintype.card_sum,Fintype.card_unit,pow_succ]
  have hP : 1≤(2:ℕ)^b := Nat.pow_pos (by decide)
  change Fintype.card L+1≤2^b*2
  omega

theorem positive_emitter_registers {q c n : ℕ} (M : Program q c) (a z : ℕ)
    (x : Fin n→Bool) :
    let cap := logarithmicCut a z
    let w := size q n (cap n)
    let L := Layout w (Fin w)
    let e := codeEdge (fullControl M cap x)
    let b := (13*(2*a+1))*inputBits n+(14*(q+c+1)+26*(z+1)+45)
    Fintype.card (MatrixEmitterRegisters (dagWidth L) (edgeList e).length)≤
      2^(26*(2*(b+1)+2)+3) := by
  dsimp only
  exact streamedRegisters _ _ (positive_width q c n a z)

end P13.Diagnostics.Indexed
