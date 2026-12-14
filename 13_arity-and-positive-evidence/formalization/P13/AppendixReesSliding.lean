import P13.AppendixReesAction
import P13.AppendixSlidingSignature
import Mathlib.Data.List.Induction

/-! Appendix B.2: the exact factor formula, with the prefix group
coordinate multiplied by the ordered transition factors. -/
namespace P13.AppendixRees

open P11.FixedTyping P13.AppendixSliding
variable {A S I H J : Type*} [Semigroup S] [Group H]
variable {K : MinimalIdeal S} (R : Coordinates K I H J)
variable (v : List A → S) (k : ℕ)

/-- Product evaluation on nonempty words. The arbitrary empty value is never used. -/
def Multiplicative : Prop :=
  ∀ {u w : List A}, u ≠ [] → w ≠ [] → v (u++w) = v u*v w

variable (hK : ∀ w : List A, k ≤ w.length → v w ∈ K.carrier)

def coordinates (w : List A) (hw : k ≤ w.length) : I × H × J :=
  R.pack.symm ⟨v w,hK w hw⟩

theorem coordinates_congr {x y : List A} (he : x=y) (hx : k ≤ x.length) (hy : k ≤ y.length) :
    coordinates R v k hK x hx = coordinates R v k hK y hy := by
  subst y
  rfl

theorem length_prefix {w : List A} (hw : k ≤ w.length) : k ≤ (w.take k).length := by
  rw [List.length_take_of_le hw]

theorem length_last {w : List A} (hw : k ≤ w.length) : k ≤ (suffix k w).length := by
  rw [length_suffix,Nat.min_eq_left hw]

theorem suffix_col (hm : Multiplicative v) (j₀ : J) (hk : 0 < k)
    {w : List A} (hw : k ≤ w.length) :
    (coordinates R v k hK w hw).2.2 =
      (coordinates R v k hK (suffix k w) (length_last k hw)).2.2 := by
  let front := w.take (w.length-k)
  let rear := suffix k w
  have hpart : front++rear=w := List.take_append_drop ..
  by_cases hfr : front=[]
  · have he : rear=w := by simpa [hfr] using hpart
    have he' : suffix k w=w := he
    rw [coordinates_congr R v k hK he' (length_last k hw) hw]
  · have hne : rear ≠ [] := fun he => by
      have hL := length_last k hw
      change k ≤ rear.length at hL
      rw [he] at hL
      exact (Nat.not_le_of_gt hk) hL
    have hE : v w=v front*v rear := hpart ▸ hm hfr hne
    have hAct := R.left_column j₀ (hK rear (length_last k hw)) (v front)
    have he : ⟨v w,hK w hw⟩ =
        (⟨v front*v rear,K.mul_mem_left (hK rear (length_last k hw))⟩ :
          {x : S // x ∈ K.carrier}) := Subtype.ext hE
    unfold coordinates
    rw [he]
    exact hAct

noncomputable def factor (i₀ : I) (F : List A) : H :=
  if hf : k+1 ≤ F.length then
    let pre := coordinates R v k hK (F.take k)
      (length_prefix k ((Nat.le_succ _).trans hf))
    (R.rightAction i₀ pre.2.2 (v (F.drop k))).1
  else 1

theorem factor_at_step (i₀ : I) {w : List A} (hw : k ≤ w.length) (a : A) :
    factor R v k hK i₀ (suffix k w++[a]) =
      (R.rightAction i₀ (coordinates R v k hK (suffix k w) (length_last k hw)).2.2 (v [a])).1 := by
  have hlen : (suffix k w).length=k := by rw [length_suffix,Nat.min_eq_left hw]
  have hlen' : k+1 ≤ (suffix k w++[a]).length := by simp [hlen]
  unfold factor
  rw [dif_pos hlen']
  have hpre : (suffix k w++[a]).take k=suffix k w :=
    (List.take_append_of_le_length hlen.ge).trans (List.take_of_length_le hlen.le)
  have hpost : (suffix k w++[a]).drop k=[a] := by
    simpa only [hlen,Nat.add_zero,List.drop_zero] using
      (List.drop_append (l₁:=suffix k w) (l₂:=[a]) 0)
  rw [hpost]
  rw [coordinates_congr R v k hK hpre _ (length_last k hw)]

theorem raw_step {ν : List A → H} (hk : 0 < k) {w : List A} (hw : k ≤ w.length) (a : A) :
    rawProduct k ν (w++[a]) = rawProduct k ν w * ν (suffix k w++[a]) := by
  simp only [rawProduct,windows_append_letter hk hw,List.map_append,List.prod_append,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

theorem coordinates_formula (hm : Multiplicative v) (hk : 0 < k) (i₀ : I) (j₀ : J)
    (w : List A) (hw : k ≤ w.length) :
    coordinates R v k hK w hw =
      ((coordinates R v k hK (w.take k) (length_prefix k hw)).1,
       (coordinates R v k hK (w.take k) (length_prefix k hw)).2.1 *
         rawProduct k (factor R v k hK i₀) w,
       (coordinates R v k hK (suffix k w) (length_last k hw)).2.2) := by
  induction w using List.reverseRecOn with
  | nil => exact ((Nat.not_le_of_gt hk) hw).elim
  | append_singleton w a ih =>
    rename_i hw
    by_cases hp : k ≤ w.length
    · have hn : w ≠ [] := fun h => by rw [h] at hp; exact (Nat.not_le_of_gt hk) hp
      let prev := coordinates R v k hK w hp
      let next := coordinates R v k hK (w++[a]) hw
      have hPrev : R.val prev = v w := R.val_coord ..
      have hNext : R.val next = v (w++[a]) := R.val_coord ..
      have hAct := R.right_multiply i₀ prev.1 prev.2.1 prev.2.2 (v [a])
      simp only [Prod.mk.eta,hPrev] at hAct
      have he : next =
        (prev.1,prev.2.1*(R.rightAction i₀ prev.2.2 (v [a])).1,
          (R.rightAction i₀ prev.2.2 (v [a])).2) := by
        apply R.pack.injective
        apply Subtype.ext
        rw [show (R.pack next).val=v (w++[a]) from hNext,hm hn (by simp)]
        exact hAct
      have hpre : (w++[a]).take k=w.take k := List.take_append_of_le_length hp
      have hc : coordinates R v k hK ((w++[a]).take k) (length_prefix k hw) =
          coordinates R v k hK (w.take k) (length_prefix k hp) := by
        exact coordinates_congr R v k hK hpre _ _
      have hcol := suffix_col R v k hK hm j₀ hk hw
      have hlast := suffix_col R v k hK hm j₀ hk hp
      have hRow := congrArg Prod.fst (ih hp)
      have hGroup := congrArg (fun p => p.2.1) (ih hp)
      change next = _
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [he,hc]; exact hRow
      · rw [he,hc,raw_step k hk hp a,
          factor_at_step R v k hK i₀ hp a,←hlast]
        change prev.2.1 * _ =
          (coordinates R v k hK (w.take k) (length_prefix k hp)).2.1 * (_ * _)
        rw [←mul_assoc]
        exact congrArg (fun g => g * (R.rightAction i₀ prev.2.2 (v [a])).1) hGroup
      · exact hcol
    · have hlen : (w++[a]).length=k := by
        simp only [List.length_append,List.length_singleton] at hw ⊢
        omega
      have hpre := List.take_of_length_le hlen.le
      have hsuf := suffix_short hlen.le
      have hwProd : rawProduct k (factor R v k hK i₀) (w++[a])=1 := by
        simp [rawProduct,windows_short hlen.le]
      rw [hwProd,mul_one]
      rw [coordinates_congr R v k hK hpre _ hw,coordinates_congr R v k hK hsuf _ hw]

end P13.AppendixRees
