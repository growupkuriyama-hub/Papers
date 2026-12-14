import P13.LogspaceRuntime.WorkTapePacked
import P13.LogspaceRuntime.WorkTapeReductions

/-! Run the verified inductive-counting verifier on a general
bounded-work-tape machine's packed configuration graph. A transition
query reads one input symbol and works on one packed work word; the
graph is never put in writable storage. -/
namespace P11.Complexity.WorkTape

open P11.FixedTyping.LabelledGraph

def packedDagEdge {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    Fin (width q n k) → Fin (width q n k) → Bool :=
  Layered.edgeBit (packedOrdinalStep (k:=k) M input) (clock q n k)

theorem packedDagEdge_eq {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    packedDagEdge (k:=k) M input = dagEdge M input := by
  have he : packedOrdinalStep (k:=k) M input = ordinalStep (k:=k) M input :=
    funext (fun p => funext (fun a => packedOrdinalStep_eq M input p a))
  rw [packedDagEdge,he,dagEdge]

def packedArcBit {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (p z : Fin (size q n k)) : Bool :=
  Stream.Config.seek (fun a => decide (packedOrdinalStep M input p a=z)) c

theorem packedArcBit_iff {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (p z : Fin (size q n k)) :
    packedArcBit M input p z = true ↔ HasArc (packedOrdinalStep M input) p z := by
  rw [packedArcBit,Stream.Config.seek_spec,HasArc]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,a.isLt,h⟩⟩

/-- Nonacceptance of any bounded-tape program has an exact
inductive-counting certificate over its ordinal configurations.
The universal source program is not required to be acyclic. -/
theorem not_accepts_iff_counting {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    let w := size q n k
    let d := packedOrdinalStep (k:=k) M input
    let states := List.finRange w
    (¬ Accepts M input k) ↔
      ∃ z, Stream.Counts d (first q c n k M) (packedArcBit M input) states (w-1) z ∧
        Stream.Survey d (first q c n k M) (w-1) (fun i => decide (i=last q n k))
          states z false := by
  dsimp only
  have he : packedOrdinalStep (k:=k) M input = ordinalStep (k:=k) M input :=
    funext (fun p => funext (fun a => packedOrdinalStep_eq M input p a))
  have h := Stream.nonreach_iff_counting (packedOrdinalStep (k:=k) M input)
    (first q c n k M) (last q n k) (packedArcBit M input) (packedArcBit_iff M input)
    (List.finRange (size q n k)) (List.nodup_finRange _) (fun x => List.mem_finRange x)
  rw [Fintype.card_fin] at h
  have hr : Reach (packedOrdinalStep (k:=k) M input) (first q c n k M) (last q n k) ↔
      Accepts M input k := he.symm ▸ ordinal_accepts M input
  exact (not_congr hr.symm).trans h

/-- Logarithmic-width scratch layout for inductive counting with
the local packed machine-edge test. The bound covers the survey
registers and three machine words plus local finite control. -/
abbrev MachineCountingRegisters (q c n k : ℕ) :=
  Stream.CountingRegisters (size q n k) c × (Fin 3 → Fin (size q n k+1)) × Fin 16

theorem machine_counting_bits (q c n k b : ℕ) (hs : size q n k≤2^b) (hc : c≤2^b) :
    Fintype.card (MachineCountingRegisters q c n k) ≤ 2^(12*b+20) := by
  let s := size q n k
  have hb : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
  have hs' : s+1 ≤ 2^(b+1) := by
    change s ≤ 2^b at hs
    rw [pow_add]
    change _ ≤ (2:ℕ)^b*2
    omega
  have hc' : c+1 ≤ 2^(b+1) := by
    rw [pow_add]
    change _ ≤ (2:ℕ)^b*2
    omega
  have hh : Fintype.card ((Fin 3 → Fin (s+1)) × Fin 16) = (s+1)^3*16 := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  rw [show Fintype.card (MachineCountingRegisters q c n k) =
      Fintype.card (Stream.CountingRegisters s c) * Fintype.card ((Fin 3 → Fin (s+1)) × Fin 16)
      from Fintype.card_prod _ _,hh,Stream.countingRegisters_card]
  calc
    _ ≤ (16*(2^(b+1))^8*2^(b+1))*((2^(b+1))^3*16) :=
      Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs' 8)) hc')
        (Nat.mul_le_mul (Nat.pow_le_pow_left hs' 3) le_rfl)
    _ = _ := by
      have he : 4+((b+1)*8)+(b+1)+((b+1)*3+4) = 12*b+20 := by omega
      rw [show (16:ℕ)=2^4 from rfl,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,he]

end P11.Complexity.WorkTape
