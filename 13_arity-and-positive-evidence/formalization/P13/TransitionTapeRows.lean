import P13.PackedArcRead
import P13.IndexedDiagnosticMembership

/-! An explicit transition table can be supplied on a read-only bit
tape. Row queries read only the addressed cell's bits. The dimensions
are separate parameters for this adapter; their header initialization
and the query's address arithmetic are not binary-tape code here. -/
namespace P13.Diagnostics.Indexed.TransitionTape

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config

def address {n m w : ℕ} (p : Fin n) (a : Fin m) (b : Fin w) : Fin (n*(m*w)) :=
  finProdFinEquiv (p,finProdFinEquiv (a,b))

def raw {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n) : Fin (n*(m*w))→Bool := fun i =>
  let (p,r) := (finProdFinEquiv (m:=n) (n:=m*w)).symm i
  let (a,b) := (finProdFinEquiv (m:=m) (n:=w)).symm r
  (Fin.castLE h (d p a)).val.testBit b.val

theorem raw_address {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p : Fin n) (a : Fin m) (b : Fin w) :
    raw h d (address p a b)=(d p a).val.testBit b.val := by
  simp [raw,address]

def inputIndex {N : ℕ} (p : Fin N) : Fin (N+2) :=
  ⟨p.val+1,by have := p.isLt; omega⟩

theorem read_inner {N : ℕ} (x : Fin N→Bool) (p : Fin N) :
    readInput x (inputIndex p)=.bit (x p) := by
  have hp := p.isLt
  simp [readInput,inputIndex,show ¬p.val+1=0 by omega,show p.val+1≤N by omega]

def readBit {N : ℕ} (x : Fin N→Bool) (head : Fin (N+2)) (p : Fin N) : Bool :=
  let target := inputIndex p
  match readInput x (advance target (dist target head) head) with
  | .bit b => b
  | _ => false

theorem readBit_exact {N : ℕ} (x : Fin N→Bool) (head : Fin (N+2)) (p : Fin N) :
    readBit x head p=x p := by
  rw [readBit,advance_end _ _ _ le_rfl,read_inner]

def readCell {n m w : ℕ} (x : Fin (n*(m*w))→Bool) (head : Fin (n*(m*w)+2))
    (p : Fin n) (a : Fin m) : Fin (2^w) :=
  (tapeCodec w).symm (fun b => readBit x head (address p a b))

theorem readCell_exact {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (head : Fin (n*(m*w)+2)) (p : Fin n) (a : Fin m) :
    readCell (raw h d) head p a=Fin.castLE h (d p a) := by
  apply (tapeCodec w).injective
  rw [readCell,Equiv.apply_symm_apply]
  funext b
  rw [readBit_exact,raw_address,tapeCodec_bit]
  rfl

def decodedTable {n m w : ℕ} (x : Fin (n*(m*w))→Bool) (head : Fin (n*(m*w)+2))
    (p : Fin n) (a : Fin m) : Fin n :=
  let v := (readCell x head p a).val
  if h : v<n then ⟨v,h⟩ else p

theorem decodedTable_exact {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (head : Fin (n*(m*w)+2)) : decodedTable (raw h d) head=d := by
  funext p a
  have hp := (d p a).isLt
  rw [decodedTable,readCell_exact]
  change (if h : (d p a).val<n then ⟨(d p a).val,h⟩ else p)=d p a
  exact dif_pos hp

theorem ordinalEdge_on_raw {n m w b : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (head : Fin (n*(m*w)+2)) :
    ordinalEdge (b:=b) (decodedTable (raw h d) head)=ordinalEdge (b:=b) d := by
  rw [decodedTable_exact]

theorem table_run_on_raw {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (head : Fin (n*(m*w)+2)) (hn : 0<n) (hm : 0<m) :
    P11.Complexity.IndexedMachine.Run (dagMembership (decodedTable (raw h d) head))
      (dagMembershipStart n m) () ↔ TableCondition d := by
  rw [decodedTable_exact]
  exact dagMembership_exact d hn hm

end P13.Diagnostics.Indexed.TransitionTape
