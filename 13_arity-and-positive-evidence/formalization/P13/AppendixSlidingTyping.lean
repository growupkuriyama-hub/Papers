import P13.Stage5ReesRatio
import P13.AppendixIdealEntry
import P11.PositiveTyping
import P11.GuardedBlocks

open Classical

/-! Instantiate the ordered-product coordinate lemma with the actual
positive-word morphism. The ideal-entry bound supplies the window width. -/
namespace P13.AppendixSliding

open P11.FixedTyping
variable {A S I H J : Type*} [Semigroup S] [Group H]

def positiveWord (w : List A) (hw : w≠[]) : PosWord A :=
  ⟨FreeMonoid.ofList w,fun he => hw (FreeMonoid.ofList.injective he)⟩

noncomputable def positiveValue (s : PosWord A →ₙ* S) (d : S) (w : List A) : S :=
  if hw : w≠[] then s (positiveWord w hw) else d

theorem positiveValue_pos (s : PosWord A →ₙ* S) (d : S) {w : List A} (hw : w≠[]) :
    positiveValue s d w=s (positiveWord w hw) := by simp [positiveValue,hw]

theorem positiveValue_append (s : PosWord A →ₙ* S) (d : S) :
    P13.AppendixRees.Multiplicative (positiveValue s d) := by
  intro u v hu hv
  have hA := List.append_ne_nil_of_left_ne_nil hu v
  simp only [positiveValue_pos s d hA,positiveValue_pos s d hu,positiveValue_pos s d hv]
  have hEq : positiveWord (u++v) hA=positiveWord u hu*positiveWord v hv := rfl
  rw [hEq,map_mul]

theorem lifted_word_product (s : PosWord A →ₙ* S) (w : List A) :
    extendTyping s (FreeMonoid.ofList w) =
      P13.AppendixIdeal.prod (w.map fun a => s (letter a)) := by
  induction w with
  | nil => exact map_one (extendTyping s)
  | cons a w ih =>
    change extendTyping s ((letter a).val * FreeMonoid.ofList w) =
      (s (letter a) : WithOne S) * P13.AppendixIdeal.prod (w.map fun b => s (letter b))
    rw [map_mul,extendTyping_pos,ih]

theorem positiveValue_enters [Fintype S] (K : MinimalIdeal S)
    (hAll : ∀ e : S,e*e=e → e ∈ K.carrier)
    (s : PosWord A →ₙ* S) (d : S) (h : 0 < Fintype.card S)
    (w : List A) (hw : Fintype.card S ≤ w.length) :
    positiveValue s d w ∈ K.carrier := by
  have hn : w≠[] := fun he => by rw [he,List.length_nil] at hw; omega
  obtain ⟨x,hx,hx'⟩ := P13.AppendixIdeal.long_product_enters K hAll (w.map fun a => s (letter a)) (by simpa using hw)
  have he := (lifted_word_product s w).trans hx'.symm
  change extendTyping s (positiveWord w hn).val = (x : WithOne S) at he
  rw [extendTyping_pos] at he
  rw [positiveValue_pos s d hn,Option.some.inj he]
  exact hx

theorem values_congr_of_coordinates {k : ℕ} {K : MinimalIdeal S}
    (R : P13.AppendixRees.Coordinates K I H J)
    (s : PosWord A →ₙ* S) (d : S) (hk : 0 < k)
    (hK : ∀ w : List A,k ≤ w.length → positiveValue s d w ∈ K.carrier) (i₀ : I) (j₀ : J)
    {u v : List A}
    (h : signature k (P13.AppendixRees.factor R (positiveValue s d) k hK i₀) u =
      signature k (P13.AppendixRees.factor R (positiveValue s d) k hK i₀) v) :
    positiveValue s d u=positiveValue s d v := by
  unfold signature at h
  have hW := congrArg Prod.fst h
  by_cases hu : 2*k ≤ u.length
  · have hv := (long_congr hW).mp hu
    have hU : k ≤ u.length := by omega
    have hV : k ≤ v.length := by omega
    have hP : u.take k=v.take k := by simpa using congrArg (prefixCode k) hW
    have hQ : suffix k u=suffix k v := by simpa using congrArg (suffixCode k) hW
    have hG := rawProduct_congr h
    have hEq : P13.AppendixRees.coordinates R (positiveValue s d) k hK u hU =
        P13.AppendixRees.coordinates R (positiveValue s d) k hK v hV := by
      have hFormula w hw := P13.AppendixRees.Stage5.ratio_action_product R (positiveValue s d) k hK
        (positiveValue_append s d) hk i₀ j₀ w hw
      rw [hFormula u hU,hFormula v hV,hG,
        P13.AppendixRees.coordinates_congr R (positiveValue s d) k hK hP _ _,
        P13.AppendixRees.coordinates_congr R (positiveValue s d) k hK hQ _ _]
    simpa only [P13.AppendixRees.coordinates,R.val_coord] using congrArg R.val hEq
  · rw [short_congr hW (by omega)]

end P13.AppendixSliding
