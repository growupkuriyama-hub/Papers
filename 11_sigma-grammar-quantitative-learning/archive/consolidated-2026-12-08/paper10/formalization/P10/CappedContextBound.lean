import P10.BinarySwitchBridge

namespace P10

theorem BinarySwitch.CappedCertificate.context_bound {N A H : Type}
    [DecidableEq A] [Fintype H] [DecidableEq H]
    (a : Algebra (semigroupSignature N) A) (R : A → A → Prop) (cap : Nat)
    (cert : BinarySwitch.CappedCertificate (binaryEval a) R cap)
    (c : LinearContext (semigroupSignature N) H) (p p' : H → A)
    (hR : ∀ i, R (p i) (p' i)) (hfull : FullySensitive a c p p') :
    Fintype.card H < cap := by
  let t := c.toBinary a p p'
  have ht : t.Sensitive (binaryEval a) := by
    intro hs
    obtain ⟨s,hu,hv⟩ := (t.switched_exact (binaryEval a) _).mp hs
    obtain ⟨u,he,htrue⟩ := c.toBinary_simulates a p p' s
    have hne := c.boolSensitive_of_full a p p' hfull u (he.symm.trans
      (hv.trans (c.toBinary_base a p p')))
    obtain ⟨i,hi⟩ := htrue hu
    have hh := congrFun hne i
    simp [hi] at hh
  have hb := cert.hole_bound (binaryEval a) R cap t
    (c.toBinary_allowed a p p' R hR) ht
  change (c.toBinary a p p').holes < cap at hb
  rw [c.toBinary_count,Nat.card_eq_fintype_card] at hb
  exact hb

end P10
