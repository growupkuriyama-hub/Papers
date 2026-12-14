import P13.PhysicalRegisterEqual
import P13.PackedOrdinalArithmetic

/-! The target configuration can be checked by its decoded fields.
A caller does not have to repack a whole ordinal just to compare a
live successor with a proposed vertex. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem activeRank_eq_fields {q n k : ℕ} (s t : Fin q) (i I : Fin (n+2))
    (j J : Fin (k+1)) (w W : Fin (2^(k+1))) :
    activeRank s i j w=activeRank t I J W ↔ s=t ∧ i=I ∧ j=J ∧ w=W := by
  constructor
  · intro h
    have he := congrArg (packedCodec q n k) h
    simpa only [activeRank_decode,Option.some.injEq,Prod.mk.injEq] using he
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

def targetDigits {q n k : ℕ} (state : Fin q) (p : Fin (n+2)) (qHead : Fin (k+1))
    (w : Fin (2^(k+1))) (state' : Fin q) (v j word : ℕ) : Bool :=
  decide (state=state') && decide (p.val=v) && decide (qHead.val=j) && decide (w.val=word)

theorem target_digits_eq {q n k : ℕ} (s t : Fin q) (i I : Fin (n+2))
    (j J : Fin (k+1)) (w W : Fin (2^(k+1))) :
    targetDigits s i j w t I.val J.val W.val=true ↔ activeRank s i j w=activeRank t I J W := by
  simp [targetDigits,activeRank_eq_fields,Fin.val_inj,and_assoc]

private theorem fieldFirstRead {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {stop : Fin q→Bool} {s u : Config q n} {as : List (Fin c)}
    (h : FirstExit M x stop s as u) : read (TwoTrack.step M x) s as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem physical_field_agreement {C n : ℕ} (a b : Fin C) (x : Fin n→Bool) (i : Fin (n+2))
    (base : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t base=marker) (hRows : Rows t (base+1) ws) (hr : t (base+1+C*ws.length)=marker) :
    let P := compile (program (c:=1) .compare a b false)
    let start := encode (active (ready a false) i (base+1) t)
    let flag := decide (value (column a ws)≠value (column b ws))
    ∃ as : List (Fin 1), as.length≤4*(4*(C*ws.length)+2) ∧
      Within P x (2*(base+1+C*ws.length)+1) start as ∧
      read (unboundedStep P x) start as=encode (active (done flag) i base t) := by
  obtain ⟨as,hT,hS,hE⟩ := register_equal_first a b x i base t ws hl hRows hr
  refine ⟨expand as,?_,hS.expand,?_⟩
  · rw [Counter.expand_length]
    exact Nat.mul_le_mul_left _ hT
  · exact (read_expand _ _ _ _).trans (congrArg encode (fieldFirstRead hE))

end P13.Diagnostics.Indexed.PhysicalAdapter
