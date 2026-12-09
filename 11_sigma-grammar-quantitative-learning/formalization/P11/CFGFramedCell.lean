import P11.CFGLengthObserver
import Mathlib.Algebra.BigOperators.Fin
import P11.CFGResidueShortening

/-! Protect a literal head and tail of total length 4D+1.
The protected head can be extended from the forced literal head, so
every shortening preserving these fringes remains long. -/

namespace P11.FixedTyping.AlignedBlocks

open LetterTransducer BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A} {X : N}

def HasEnds (head tail word : List A) : Prop :=
  ∃ u, word=head++u++tail

private theorem expanded_singletons (u : List A) :
    expand (u.map fun a => (⟨[a],rfl⟩ : Block A 1))=u := by
  induction u <;> simp_all

private theorem ends_iff_run (head tail w : List A) :
    HasEnds head tail w ↔
      ∃ out, (transducer 1 head tail).Run
        ⟨start head,start_live 1 head tail (by decide)⟩ w out
        ⟨stop tail,stop_live 1 head tail (by decide)⟩ := by
  constructor
  · rintro ⟨u,hu⟩
    let out := u.map fun a => (⟨[a],rfl⟩ : Block A 1)
    have hr := (accepting_iff (pre:=head) (tail:=tail) (by decide : 0<1) w out).mpr
      (by simpa only [out,expanded_singletons] using hu)
    obtain ⟨_,h⟩ := restore_run (by decide : 0<1) hr (start_live 1 head tail (by decide))
    exact ⟨out,h⟩
  · rintro ⟨out,hr⟩
    exact ⟨expand out,(accepting_iff (by decide : 0<1) w out).mp (forget_run hr)⟩

/-- Shortest framed witness with a prescribed residue and polynomial
height independently of the terminal types. The preserved positive
length is enforced by the literal fringe lengths, not by the yield
of a shortest representative of an output type. -/
theorem shortest_with_ends [Fintype N] [Finite A] {D : ℕ} (hD : 0<D)
    (head tail : List A) (p : G.Parse X) (hp : HasEnds head tail p.yield) :
    ∃ q : G.Parse X, HasEnds head tail q.yield ∧
      q.yield.length ≡ p.yield.length [MOD D] ∧
      q.height ≤ Fintype.card N*((head.length+tail.length+3)*D)^2 ∧
      ∀ t : G.Parse X, HasEnds head tail t.yield →
        t.yield.length ≡ p.yield.length [MOD D] → q.yield.length≤t.yield.length := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite (State 1 head tail)
  let F := transducer 1 head tail
  let k : Fin D := ⟨p.yield.length%D,Nat.mod_lt _ hD⟩
  obtain ⟨q,hq,hmod,hh,hmin⟩ :=
    shortest_meter_height F hD (k:=k) ⟨p,(ends_iff_run head tail _).mp hp,rfl⟩
  have hK := state_card_bound 1 head tail
  simp only [Fin.sum_univ_one,Fin.val_zero,pow_zero] at hK
  have hC : Fintype.card (State 1 head tail)≤head.length+tail.length+3 := by omega
  have hH := Nat.mul_le_mul_left (Fintype.card N) (Nat.pow_le_pow_left (Nat.mul_le_mul_right D hC) 2)
  exact ⟨q,(ends_iff_run head tail _).mpr hq,hmod,hh.trans hH,
    fun t ht he => hmin t ((ends_iff_run head tail _).mp ht) he⟩

/-- Long-cell recovery with a frozen literal head and tail.
The head is extended to protect enough letters for the same long
input test to apply after a length-saving contraction. -/
theorem frame_long_cell {D E : ℕ} {pre tail : List A} {s t : State D pre tail} {w : List A}
    (hD : 0<D) (hDE : D≤E) (hp : pre.length<E) (ht : tail.length<E)
    (hw : 4*E<w.length) (hr : ∃ out ≠ ([] : List (Block A D)), (transducer D pre tail).Run s w out t) :
    ∃ H K, H.length+K.length=4*E+1 ∧ HasEnds H K w ∧
      ∀ w', HasEnds H K w' → w'.length ≡ w.length [MOD D] →
        ∃ out ≠ ([] : List (Block A D)), (transducer D pre tail).Run s w' out t := by
  obtain ⟨α,b,β,c,u,he,hx,hw',⟨v,hv⟩,hdiv⟩ :=
    (long_cell_iff hD hDE hp ht hw).mp hr
  have hinput : w=α++v++c++β := by rw [← hv] at hw'; simpa [List.append_assoc] using hw'
  have hα : α.length≤pre.length := by
    rcases s with ⟨src,hsrc⟩
    change Entry src α b at he
    cases he with
    | prefixPart => exact hsrc.2.length_le
    | inBody => simp
  have hcβ : c.length+β.length<E := by
    rcases t with ⟨dst,hdst⟩
    change Exit tail dst β c at hx
    cases hx with
    | inBody => exact (by simpa using hdst : c.length<D).trans_le hDE
    | suffixPart β r hβ heq =>
      have hl := congrArg List.length heq
      simp only [List.length_append] at hl
      simp
      omega
  have hlen := congrArg List.length hinput
  simp only [List.length_append] at hlen
  let k := 4*E+1-(α.length+c.length+β.length)
  have hk : k≤v.length := by dsimp only [k]; omega
  let H := α++v.take k
  let K := c++β
  have hH : H.length+K.length=4*E+1 := by
    simp only [H,K,List.length_append,List.length_take,Nat.min_eq_left hk]
    dsimp only [k]
    omega
  refine ⟨H,K,hH,⟨v.drop k,?_⟩,?_⟩
  · rw [hinput]
    simp only [H,K,List.append_assoc]
    have e := List.take_append_drop k v
    simpa only [List.append_assoc] using congrArg (fun y => α++y++c++β) e.symm
  · rintro w' ⟨v',hw'⟩ hmod
    have he' : w' = α++(v.take k++v')++c++β := by
      simpa only [H,K,List.append_assoc] using hw'
    have hwlong : 4*E<w'.length := by
      have h := congrArg List.length hw'
      simp only [List.length_append] at h
      omega
    have hmod' : (v.take k++v').length ≡ v.length [MOD D] := by
      unfold Nat.ModEq at hmod ⊢
      have h' : α.length + (v.take k ++ v').length + (c.length+β.length) ≡
          α.length + v.length + (c.length+β.length) [MOD D] := by
        unfold Nat.ModEq
        simpa only [he',hinput,List.length_append,Nat.add_assoc] using hmod
      exact Nat.ModEq.add_left_cancel' α.length
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (c.length+β.length)) h')
    have hdiv' : D∣ b.length+v.length := by
      rw [← hv] at hdiv
      simpa [List.length_append,← Nat.add_assoc] using hdiv
    have hdiv'' := ((hmod'.add_left b.length).dvd_iff (dvd_refl D)).mpr hdiv'
    apply (long_cell_iff hD hDE hp ht hwlong).mpr
    exact ⟨α,b,β,c,(v.take k++v')++c,he,hx,by simpa only [List.append_assoc] using he',
      List.suffix_append _ _,by simpa [List.length_append,← Nat.add_assoc] using hdiv''⟩

end P11.FixedTyping.AlignedBlocks
