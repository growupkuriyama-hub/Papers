import P10.BinarySwitchChecker
import P10.CancellativeLayer

namespace P10

section
variable {N A : Type} (a : Algebra (semigroupSignature N) A)

private theorem fin2_cases (i : Fin 2) : i=0 ∨ i=1 := (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i

theorem binaryEval_of_vector (v : Fin 2 → A) : binaryEval a (v 0) (v 1) = a.op none v := by
  change a.op none ![v 0,v 1] = a.op none v
  congr 1
  funext i
  rcases fin2_cases i with rfl | rfl <;> rfl

noncomputable def LinearContext.toBinary {H : Type}
    (c : LinearContext (semigroupSignature N) H) : (p p' : H → A) → BinarySwitch A := by
  induction c with
  | ground t => exact fun _ _ => .fixed (t.eval a)
  | hole => exact fun p p' => .hole (p PUnit.unit) (p' PUnit.unit)
  | fork f cs ih =>
    cases f with
    | none =>
      exact fun p p' => BinarySwitch.fork (ih 0 (fun h => p ⟨0,h⟩) (fun h => p' ⟨0,h⟩)) (ih 1 (fun h => p ⟨1,h⟩) (fun h => p' ⟨1,h⟩))
    | some x => exact fun _ _ => .fixed (a.op (some x) fun i => Fin.elim0 i)

theorem LinearContext.toBinary_base {H : Type} (c : LinearContext (semigroupSignature N) H)
    (p p' : H → A) : (c.toBinary a p p').base (binaryEval a) = c.value a p := by
  induction c with
  | ground => rfl
  | hole => rfl
  | fork f cs ih =>
    cases f with
    | none =>
      change binaryEval a
        (((cs 0).toBinary a (fun h => p ⟨0,h⟩) (fun h => p' ⟨0,h⟩)).base (binaryEval a))
        (((cs 1).toBinary a (fun h => p ⟨1,h⟩) (fun h => p' ⟨1,h⟩)).base (binaryEval a)) = _
      rw [ih 0,ih 1]
      exact binaryEval_of_vector a (fun j => (cs j).value a (fun h => p ⟨j,h⟩))
    | some x =>
      simp only [toBinary,BinarySwitch.base,value]
      congr 1
      funext i
      exact Fin.elim0 i

theorem LinearContext.toBinary_count {H : Type} (c : LinearContext (semigroupSignature N) H)
    (p p' : H → A) : (c.toBinary a p p').holes = Nat.card H := by
  induction c with
  | ground => simp [toBinary,BinarySwitch.holes]
  | hole => simp [toBinary,BinarySwitch.holes]
  | @fork f H cs ih =>
    letI : ∀ i, Fintype (H i) := fun j => (cs j).holeFintype
    rw [nat_card_sigma_finite]
    cases f with
    | none =>
      change ((cs 0).toBinary a (fun h => p ⟨0,h⟩) (fun h => p' ⟨0,h⟩)).holes +
        ((cs 1).toBinary a (fun h => p ⟨1,h⟩) (fun h => p' ⟨1,h⟩)).holes = _
      rw [ih 0,ih 1,Fin.sum_univ_two]
    | some x => simp [toBinary,BinarySwitch.holes]

theorem LinearContext.toBinary_allowed {H : Type} (c : LinearContext (semigroupSignature N) H)
    (p p' : H → A) (R : A → A → Prop) (h : ∀ i, R (p i) (p' i)) :
    (c.toBinary a p p').Allowed R := by
  induction c with
  | ground => trivial
  | hole => exact h PUnit.unit
  | fork f cs ih =>
    cases f with
    | some => trivial
    | none => exact ⟨ih 0 _ _ (fun k => h ⟨0,k⟩),ih 1 _ _ (fun k => h ⟨1,k⟩)⟩

private def glueBinary {H : Fin 2 → Type} (u : H 0 → Bool) (v : H 1 → Bool) :
    Sigma H → Bool :=
  fun x => if h : x.1=0 then u (h ▸ x.2)
    else v (((fin2_cases x.1).resolve_left h) ▸ x.2)

theorem LinearContext.toBinary_simulates {H : Type} (c : LinearContext (semigroupSignature N) H)
    (p p' : H → A) (s : (c.toBinary a p p').Choices) :
    ∃ u : H → Bool, (c.toBinary a p p').evaluate (binaryEval a) s = c.boolValue a p p' u ∧
      ((c.toBinary a p p').used s=true → ∃ i, u i=true) := by
  induction c with
  | ground => exact ⟨fun _ => false,rfl,by simp [toBinary,BinarySwitch.used]⟩
  | hole => exact ⟨fun _ => s,rfl,fun h => ⟨PUnit.unit,h⟩⟩
  | @fork f H cs ih =>
    cases f with
    | some x =>
      refine ⟨fun _ => false,?_,by simp [toBinary,BinarySwitch.used]⟩
      simp only [toBinary,BinarySwitch.evaluate,boolValue,value]
      congr 1
      funext i
      exact Fin.elim0 i
    | none =>
      let t (j : Fin 2) := (cs j).toBinary a (fun h => p ⟨j,h⟩) (fun h => p' ⟨j,h⟩)
      change ((t 0).Choices × (t 1).Choices) at s
      obtain ⟨u,hu,hu'⟩ := ih 0 _ _ (show (t 0).Choices from s.1)
      obtain ⟨v,hv,hv'⟩ := ih 1 _ _ (show (t 1).Choices from s.2)
      let z := glueBinary u v
      have hz0 (k : H 0) : z ⟨0,k⟩ = u k := by simp [z,glueBinary]
      have hz1 (k : H 1) : z ⟨1,k⟩ = v k := by simp [z,glueBinary,show (1 : Fin 2) ≠ 0 by decide]
      refine ⟨z,?_,?_⟩
      · change binaryEval a ((t 0).evaluate (binaryEval a) s.1)
            ((t 1).evaluate (binaryEval a) s.2) = _
        rw [hu,hv]
        let w (j : Fin 2) := (cs j).boolValue a (fun h => p ⟨j,h⟩)
          (fun h => p' ⟨j,h⟩) (fun h => z ⟨j,h⟩)
        change _ = a.op none w
        rw [← binaryEval_of_vector a w]
        simp only [w,hz0,hz1]
      · change ((t 0).used s.1 || (t 1).used s.2) = true → _
        intro h
        have hd : (t 0).used s.1=true ∨ (t 1).used s.2=true := by
          cases h₀ : (t 0).used s.1 <;> cases h₁ : (t 1).used s.2 <;> simp_all
        rcases hd with hl | hr
        · obtain ⟨k,hk⟩ := hu' hl
          exact ⟨⟨0,k⟩,(hz0 k).trans hk⟩
        · obtain ⟨k,hk⟩ := hv' hr
          exact ⟨⟨1,k⟩,(hz1 k).trans hk⟩

end

theorem BinarySwitch.CappedCertificate.cancellationBound {N A : Type} [DecidableEq A]
    (a : Algebra (semigroupSignature N) A) (R : A → A → Prop) (cap : Nat)
    (cert : BinarySwitch.CappedCertificate (binaryEval a) R cap)
    (hR : ∀ x y, NonleafValues a x → NonleafValues a y → R x y) :
    CancellationBound a cap := by
  intro H hH hD c p p' hp hp' hcard hfull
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
    (c.toBinary_allowed a p p' R (fun i => hR _ _ (hp i) (hp' i))) ht
  change (c.toBinary a p p').holes < cap at hb
  rw [c.toBinary_count,Nat.card_eq_fintype_card] at hb
  omega

end P10
