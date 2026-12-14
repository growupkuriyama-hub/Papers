import P13.AppendixReesSliding

/-! Stage-5 Appendix B.2. Adjoining the same prefix to words in
the same row applies a common *left* group multiplier. The
resulting ratios telescope in literal order, in a nonabelian group. -/
namespace P13.AppendixRees.Stage5

open P11.FixedTyping P13.AppendixSliding
variable {A S I H J : Type*} [Semigroup S] [Group H]
variable {K : MinimalIdeal S} (R : Coordinates K I H J)
variable (v : List A → S) (k : ℕ)
variable (hK : ∀ w : List A, k≤w.length → v w∈K.carrier)

theorem common_left_ratio (h x y : H) : (h*x)⁻¹*(h*y)=x⁻¹*y := by
  rw [mul_inv_rev, mul_assoc, ←mul_assoc h⁻¹ h y, inv_mul_cancel, one_mul]

private theorem unpack_left (j₀ : J) (p : I×H×J) (b : S) :
    R.pack.symm ⟨b*R.val p,K.mul_mem_left (R.pack p).property⟩ =
      ((R.leftAction j₀ p.1 b).1,(R.leftAction j₀ p.1 b).2*p.2.1,p.2.2) := by
  obtain ⟨i,g,j⟩ := p
  apply R.pack.injective
  rw [R.pack.apply_symm_apply]
  exact Subtype.ext (R.left_multiply j₀ j i g b)

private theorem unpack_right (i₀ : I) (p : I×H×J) (b : S) :
    R.pack.symm ⟨R.val p*b,K.mul_mem_right (R.pack p).property⟩ =
      (p.1,p.2.1*(R.rightAction i₀ p.2.2 b).1,(R.rightAction i₀ p.2.2 b).2) := by
  obtain ⟨i,g,j⟩ := p
  apply R.pack.injective
  rw [R.pack.apply_symm_apply]
  exact Subtype.ext (R.right_multiply i₀ i g j b)

private theorem prefixed_coordinates (hm : Multiplicative v) (hk : 0<k)
    (j₀ : J) {pre u : List A} (hne : pre≠[]) (hu : k≤u.length)
    (hpu : k≤(pre++u).length) :
    let p := coordinates R v k hK u hu
    coordinates R v k hK (pre++u) hpu =
      ((R.leftAction j₀ p.1 (v pre)).1,(R.leftAction j₀ p.1 (v pre)).2*p.2.1,p.2.2) := by
  let p := coordinates R v k hK u hu
  have hne' : u≠[] := by
    intro h
    simp [h] at hu
    omega
  have he : (⟨v (pre++u),hK _ hpu⟩ : {x : S // x∈K.carrier}) =
      ⟨v pre*R.val p,K.mul_mem_left (R.pack p).property⟩ := by
    apply Subtype.ext
    change v (pre++u)=v pre*R.val p
    have hp : R.val p = v u := R.val_coord ..
    rw [hp,hm hne hne']
  exact (congrArg R.pack.symm he).trans (unpack_left R j₀ p (v pre))

private theorem step_coordinates (hm : Multiplicative v) (hk : 0<k)
    (i₀ : I) {u : List A} (hu : k≤u.length) (a : A)
    (hua : k≤(u++[a]).length) :
    let p := coordinates R v k hK u hu
    coordinates R v k hK (u++[a]) hua =
      (p.1,p.2.1*(R.rightAction i₀ p.2.2 (v [a])).1,(R.rightAction i₀ p.2.2 (v [a])).2) := by
  let p := coordinates R v k hK u hu
  have hne : u≠[] := by intro h; simp [h] at hu; omega
  have hp : R.val p = v u := R.val_coord ..
  have he : (⟨v (u++[a]),hK _ hua⟩ : {x : S // x∈K.carrier}) =
      ⟨R.val p*v [a],K.mul_mem_right (R.pack p).property⟩ := by
    apply Subtype.ext
    change v (u++[a])=R.val p*v [a]
    rw [hp,hm hne (by simp)]
  exact (congrArg R.pack.symm he).trans (unpack_right R i₀ p (v [a]))

def ratio {u : List A} (hu : k≤u.length) (a : A) : H :=
  (coordinates R v k hK u hu).2.1⁻¹ *
    (coordinates R v k hK (u++[a]) (by simp; omega)).2.1

theorem ratio_prefix (hm : Multiplicative v) (hk : 0<k) (i₀ : I) (j₀ : J)
    (pre : List A) {u : List A} (hu : k≤u.length) (a : A) :
    ratio R v k hK (u:=pre++u) (by simp; omega) a =
      ratio R v k hK hu a := by
  by_cases h : pre=[]
  · subst pre
    rfl
  have hua : k≤(u++[a]).length := by simp; omega
  have hpu : k≤(pre++u).length := by simp; omega
  have hpua : k≤(pre++(u++[a])).length := by simp; omega
  have hrow := congrArg Prod.fst (step_coordinates R v k hK hm hk i₀ hu a hua)
  change (coordinates R v k hK (u++[a]) hua).1 = (coordinates R v k hK u hu).1 at hrow
  unfold ratio
  have har : (pre++u)++[a]=pre++(u++[a]) := List.append_assoc ..
  rw [coordinates_congr R v k hK har _ hpua,
    prefixed_coordinates R v k hK hm hk j₀ h hu hpu,
    prefixed_coordinates R v k hK hm hk j₀ h hua hpua]
  change (((R.leftAction j₀ (coordinates R v k hK u hu).1 (v pre)).2) *
      (coordinates R v k hK u hu).2.1)⁻¹ *
    (((R.leftAction j₀ (coordinates R v k hK (u++[a]) hua).1 (v pre)).2) *
      (coordinates R v k hK (u++[a]) hua).2.1) = _
  rw [hrow,common_left_ratio]

def ratioFactor (F : List A) : H :=
  if h : k+1≤F.length then
    (coordinates R v k hK (F.take k) (length_prefix k ((Nat.le_succ _).trans h))).2.1⁻¹ *
      (coordinates R v k hK F ((Nat.le_succ _).trans h)).2.1
  else 1

theorem ratio_factor_at_step (hm : Multiplicative v) (hk : 0<k) (i₀ : I) (j₀ : J)
    {w : List A} (hw : k≤w.length) (a : A) :
    ratioFactor R v k hK (suffix k w++[a])=ratio R v k hK hw a := by
  let u := suffix k w
  have hu : u.length=k := by exact (length_suffix ..).trans (Nat.min_eq_left hw)
  have hfull : k+1≤(u++[a]).length := by simp [hu]
  have hTake : (u++[a]).take k=u :=
    (List.take_append_of_le_length hu.ge).trans (List.take_of_length_le hu.le)
  change ratioFactor R v k hK (u++[a])=_
  unfold ratioFactor
  rw [dif_pos hfull,coordinates_congr R v k hK hTake _ hu.ge]
  have hPrefix := ratio_prefix R v k hK hm hk i₀ j₀ (w.take (w.length-k)) hu.ge a
  have hPart : w.take (w.length-k)++u=w := List.take_append_drop ..
  have hPivot : ratio R v k hK (u:=w.take (w.length-k)++u) (by simp [hu]) a =
      ratio R v k hK hw a := by
    unfold ratio
    rw [coordinates_congr R v k hK hPart _ hw,
      coordinates_congr R v k hK (congrArg (·++[a]) hPart) _ (by simp; omega)]
  exact hPrefix.symm.trans hPivot

theorem ratio_product (hm : Multiplicative v) (hk : 0<k) (i₀ : I) (j₀ : J)
    (w : List A) (hw : k≤w.length) :
    coordinates R v k hK w hw =
      ((coordinates R v k hK (w.take k) (length_prefix k hw)).1,
       (coordinates R v k hK (w.take k) (length_prefix k hw)).2.1 *
         rawProduct k (ratioFactor R v k hK) w,
       (coordinates R v k hK (suffix k w) (length_last k hw)).2.2) := by
  induction w using List.reverseRecOn with
  | nil => exact ((Nat.not_le_of_gt hk) hw).elim
  | append_singleton w a ih =>
    rename_i hw
    by_cases hp : k≤w.length
    · have hpre := List.take_append_of_le_length (l₂:=[a]) hp
      have hc := coordinates_congr R v k hK hpre (length_prefix k hw) (length_prefix k hp)
      have hrow0 := congrArg Prod.fst (step_coordinates R v k hK hm hk i₀ hp a hw)
      have hrow := congrArg Prod.fst (ih hp)
      have hg := congrArg (fun p => p.2.1) (ih hp)
      dsimp only [Prod.snd, Prod.fst] at hg
      have hcol := suffix_col R v k hK hm j₀ hk hw
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [hc]
        exact hrow0.trans hrow
      · dsimp only [Prod.snd, Prod.fst]
        rw [hc, raw_step k hk hp a, ←mul_assoc, ←hg,
          ratio_factor_at_step R v k hK hm hk i₀ j₀ hp a]
        unfold ratio
        rw [←mul_assoc,mul_inv_cancel,one_mul]
      · exact hcol
    · have hlen : (w++[a]).length=k := by
        simp only [List.length_append,List.length_singleton] at hw ⊢
        omega
      have hpre := List.take_of_length_le hlen.le
      have hsuf := suffix_short hlen.le
      simp only [rawProduct,windows_short hlen.le,List.map_nil,List.prod_nil,mul_one]
      rw [coordinates_congr R v k hK hpre _ hw,coordinates_congr R v k hK hsuf _ hw]


theorem ratio_factor_eq_action (hm : Multiplicative v) (hk : 0<k) (i₀ : I)
    (F : List A) :
    ratioFactor R v k hK F = factor R v k hK i₀ F := by
  unfold ratioFactor factor
  by_cases h : k+1≤F.length
  · rw [dif_pos h,dif_pos h]
    let u := F.take k
    let t := F.drop k
    have hu : k≤u.length := length_prefix k ((Nat.le_succ _).trans h)
    have hu' : u≠[] := by intro he; simp [he] at hu; omega
    have ht' : t≠[] := by
      intro he
      have hh : (F.drop k).length=F.length-k := List.length_drop
      change t.length=F.length-k at hh
      simp only [he,List.length_nil] at hh
      omega
    let p := coordinates R v k hK u hu
    have hp : R.val p = v u := R.val_coord ..
    have he : F=u++t := (List.take_append_drop ..).symm
    have hv : v F=v u*v t := by rw [he,hm hu' ht']
    have hsub : (⟨v F,hK F ((Nat.le_succ _).trans h)⟩ : {x : S // x∈K.carrier}) =
        ⟨R.val p*v t,K.mul_mem_right (R.pack p).property⟩ := Subtype.ext (hv.trans (congrArg (·*v t) hp.symm))
    have hP : coordinates R v k hK F ((Nat.le_succ _).trans h) =
        (p.1,p.2.1*(R.rightAction i₀ p.2.2 (v t)).1,(R.rightAction i₀ p.2.2 (v t)).2) :=
      (congrArg R.pack.symm hsub).trans (unpack_right R i₀ p (v t))
    rw [hP]
    change p.2.1⁻¹*(p.2.1*(R.rightAction i₀ p.2.2 (v t)).1)=_
    rw [←mul_assoc,inv_mul_cancel,one_mul]
  · rw [dif_neg h,dif_neg h]

/-- The literal ratio proof supplies the same coordinate formula
already consumed by the sliding-typing construction. -/
theorem ratio_action_product (hm : Multiplicative v) (hk : 0<k) (i₀ : I) (j₀ : J)
    (w : List A) (hw : k≤w.length) :
    coordinates R v k hK w hw =
      ((coordinates R v k hK (w.take k) (length_prefix k hw)).1,
       (coordinates R v k hK (w.take k) (length_prefix k hw)).2.1 *
         rawProduct k (factor R v k hK i₀) w,
       (coordinates R v k hK (suffix k w) (length_last k hw)).2.2) := by
  rw [←show ratioFactor R v k hK = factor R v k hK i₀ from
    funext (ratio_factor_eq_action R v k hK hm hk i₀)]
  exact ratio_product R v k hK hm hk i₀ j₀ w hw

end P13.AppendixRees.Stage5
