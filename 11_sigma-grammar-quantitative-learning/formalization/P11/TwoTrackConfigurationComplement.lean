import P11.TwoTrackBlankComplement
import P11.WorkTapeCounting

/-! The explicit-input machine suffices for the packed configuration
graph of any fixed source machine. This theorem deliberately gives
the verifier the literal graph as input: it is the semantic and
space bridge for the pending physical virtual-input transducer. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open P11.FixedTyping.LabelledGraph Relation

def configurationGraphInput {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    Fin (Wide.graphSize (first q c n k M) (last q n k)) → Bool :=
  Wide.graphInput (Wide.graphArc (packedArcBit M input)) (first q c n k M) (last q n k)

theorem configuration_complement_on_literal_matrix {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    Accepts (compile blankComplement) (configurationGraphInput (k:=k) M input)
      (2*complementBound (Length.width (Wide.graphSize (first q c n k M) (last q n k)))+1) ↔
      ¬ Accepts M input k := by
  have he : (fun p z => packedArcBit (k:=k) M input p z=true)=HasArc (packedOrdinalStep (k:=k) M input) :=
    funext (fun p => funext (fun z => propext (packedArcBit_iff M input p z)))
  have hs : packedOrdinalStep (k:=k) M input=ordinalStep (k:=k) M input :=
    funext (fun p => funext (fun a => packedOrdinalStep_eq M input p a))
  refine (blank_complement_iff (packedArcBit (k:=k) M input)
    (first q c n k M) (last q n k)).trans ?_
  rw [he,←reach_iff_arcPath,hs,ordinal_accepts]

theorem literal_matrix_width {N b : ℕ} (s z : Fin N) (h : N≤2^b) :
    Length.width (Wide.graphSize s z)≤2*b+4 := by
  let p := (2:ℕ)^b
  have hN : N≤p := h
  have h1 : 1≤p := Nat.one_le_pow _ _ (by decide)
  have hsq : N*N≤p*p := Nat.mul_le_mul hN hN
  have hp : p≤p*p := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p h1
  have hs := s.isLt
  have hz := z.isLt
  have hpow : (2:ℕ)^(2*b+4)=p*p*16 := by
    rw [pow_add,show 2*b=b*2 by omega,pow_mul]
    simp [p,pow_two]
  apply Length.width_min
  rw [hpow]
  unfold Wide.graphSize Wide.graphPrefix
  omega

/-- The verifier's physical tape-space envelope is affine in a
binary width for the source machine's finite configuration space,
even though the supplied explicit matrix can be much longer. -/
theorem configuration_complement_space {q c n k b : ℕ}
    (M : Program q c) (h : size q n k≤2^b) :
    2*complementBound (Length.width (Wide.graphSize (first q c n k M) (last q n k)))+1≤64*b+195 := by
  rw [blank_complement_space_exact]
  have hh := literal_matrix_width (first q c n k M) (last q n k) h
  omega

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
