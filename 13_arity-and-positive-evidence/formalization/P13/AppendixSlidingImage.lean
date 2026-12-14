import P13.AppendixSlidingSignature
import P11.PositiveTyping
import Mathlib.Data.Fintype.Sigma

/-! The actual image monoid on all words and image semigroup on
nonempty words, without treating the raw group coordinate as a
morphism. Both image constructions carry only bounded data. -/
namespace P13.AppendixSliding

open P11.FixedTyping
variable {A H : Type*} [Monoid H]

def Image (positive : Bool) (k : ℕ) (ν : List A → H) :=
  {p : WindowCode A × H // ∃ w, (positive=true → w ≠ []) ∧ signature k ν w=p}

namespace Image

variable {b : Bool} {k : ℕ} {ν : List A → H}

def mkWord (b : Bool) (k : ℕ) (ν : List A → H)
    (w : List A) (hw : b=true → w ≠ []) : Image b k ν :=
  ⟨signature k ν w,⟨w,hw,rfl⟩⟩

noncomputable def rep (c : Image b k ν) : List A := c.property.choose

theorem rep_positive (c : Image b k ν) : b=true → c.rep≠[] := c.property.choose_spec.1

theorem rep_spec (c : Image b k ν) : signature k ν c.rep=c.val := c.property.choose_spec.2

theorem mk_rep (c : Image b k ν) : mkWord b k ν c.rep c.rep_positive=c := Subtype.ext c.rep_spec

noncomputable def mul (c d : Image b k ν) : Image b k ν :=
  mkWord b k ν (c.rep++d.rep) (fun hb => List.append_ne_nil_of_left_ne_nil (c.rep_positive hb) d.rep)

theorem mul_mkWord (u v : List A) (hu : b=true → u≠[]) (hv : b=true → v≠[]) :
    mul (mkWord b k ν u hu) (mkWord b k ν v hv)=
      mkWord b k ν (u++v) (fun h => List.append_ne_nil_of_left_ne_nil (hu h) v) :=
  Subtype.ext (signature_append_congr (rep_spec _) (rep_spec _))

noncomputable instance : Semigroup (Image b k ν) where
  mul := mul
  mul_assoc c d e := by
    show mul (mul c d) e = mul c (mul d e)
    generalize hw : c.rep = u
    generalize hv : d.rep = v
    generalize hx : e.rep = w
    have hU (hb : b=true) : u≠[] := hw ▸ c.rep_positive hb
    have hV (hb : b=true) : v≠[] := hv ▸ d.rep_positive hb
    have hW (hb : b=true) : w≠[] := hx ▸ e.rep_positive hb
    have hc : c = mkWord b k ν u hU := (mk_rep c).symm.trans (Subtype.ext (congrArg (signature k ν) hw))
    have hd : d = mkWord b k ν v hV := (mk_rep d).symm.trans (Subtype.ext (congrArg (signature k ν) hv))
    have he : e = mkWord b k ν w hW := (mk_rep e).symm.trans (Subtype.ext (congrArg (signature k ν) hx))
    rw [hc,hd,he,mul_mkWord,mul_mkWord,mul_mkWord,mul_mkWord]
    apply Subtype.ext
    simp only [mkWord,List.append_assoc]

noncomputable instance : Monoid (Image false k ν) where
  __ := inferInstanceAs (Semigroup (Image false k ν))
  one := mkWord false k ν [] (by simp)
  one_mul c := by
    show mul (mkWord false k ν [] _) c=c
    rw [← mk_rep c,mul_mkWord]
    rfl
  mul_one c := by
    show mul c (mkWord false k ν [] _)=c
    rw [← mk_rep c,mul_mkWord]
    exact Subtype.ext (by simp [mkWord,c.rep_spec])

noncomputable def fullMap (k : ℕ) (ν : List A → H) : FreeMonoid A →* Image false k ν where
  toFun w := mkWord false k ν w.toList (by simp)
  map_one' := rfl
  map_mul' u v := (mul_mkWord u.toList v.toList _ _).symm

noncomputable def positiveMap (k : ℕ) (ν : List A → H) : PosWord A →ₙ* Image true k ν where
  toFun w := mkWord true k ν w.val.toList (fun _ he => w.property (FreeMonoid.toList.injective he))
  map_mul' u v := (mul_mkWord u.val.toList v.val.toList _ _).symm

theorem fullMap_onto (k : ℕ) (ν : List A → H) : Function.Surjective (fullMap k ν) := by
  intro c
  refine ⟨FreeMonoid.ofList c.rep,Subtype.ext ?_⟩
  simpa [fullMap,mkWord] using c.rep_spec

theorem positiveMap_onto (k : ℕ) (ν : List A → H) : Function.Surjective (positiveMap k ν) := by
  intro c
  refine ⟨⟨FreeMonoid.ofList c.rep,fun h => c.rep_positive rfl (FreeMonoid.ofList.injective h)⟩,Subtype.ext ?_⟩
  simpa [positiveMap,mkWord] using c.rep_spec

end Image
end P13.AppendixSliding
