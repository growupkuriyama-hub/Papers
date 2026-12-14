import P13.ParikhVectorCarry
import P13.BooleanFiniteReach
import Mathlib.Algebra.BigOperators.Pi

/-! Project the coefficient digits nondeterministically, and close
the accepting states under actual zero-output tails. The resulting
machine accepts every padded encoding of exactly the same vectors. -/
namespace P13.Parikh.Projected
open P13.MCFG P13.Parikh.VectorCarry P13.BooleanFiniteReach
open scoped BigOperators
variable {m d : ℕ} (base : Fin d→ℕ) (P : Params m d)

def edge (p : State base P) (a : Digits.Column d) (q : State base P) : Prop :=
  ∃ b : Digits.Column m,Fstep P p (b,a) q

instance (p q : State base P) (a : Digits.Column d) : Decidable (edge base P p a q) := by
  unfold edge
  infer_instance

theorem projection {a b : State base P} {l : List (Digits.Column d)} :
    Path (edge base P) a l b ↔ ∃ z : List (Both m d),Fpath P a z b ∧ z.map Prod.snd=l := by
  constructor
  · intro h
    induction h with
    | nil p => exact ⟨[],.nil p,rfl⟩
    | @cons p r q a l he hP ih =>
      obtain ⟨x,hS⟩ := he
      obtain ⟨z,hZ,hL⟩ := ih
      exact ⟨(x,a)::z,.cons hS hZ,congrArg (a::·) hL⟩
  · rintro ⟨z,hZ,rfl⟩
    induction hZ with
    | nil p => exact .nil p
    | cons he hP ih => exact .cons ⟨_,he⟩ ih

def zeroColumn {d : ℕ} : Digits.Column d := fun _ => false

def accepting : Finset (State base P) :=
  reaches (fun p q => edge base P q zeroColumn p) (finish base P)

theorem accepting_iff (q : State base P) :
    q∈accepting base P ↔
      ∃ n,Path (edge base P) q (List.replicate n zeroColumn) (finish base P) := by
  rw [accepting,reaches_exact,←reach_fixed_word]
  exact ⟨fun h => h.reverse,fun h => h.reverse⟩

def ValidWord (l : List (Digits.Column d)) : Prop :=
  ∃ q∈accepting base P,Path (edge base P) (start base P) l q

theorem extend_iff (l : List (Digits.Column d)) :
    ValidWord base P l ↔ ∃ p,Path (edge base P) (start base P) (Digits.pad l p) (finish base P) := by
  constructor
  · rintro ⟨q,hq,hr⟩
    obtain ⟨n,hN⟩ := (accepting_iff base P q).mp hq
    exact ⟨n,hr.append hN⟩
  · rintro ⟨n,hr⟩
    obtain ⟨q,hL,hR⟩ := hr.split l (List.replicate n zeroColumn)
    exact ⟨q,(accepting_iff base P q).mpr ⟨n,hR⟩,hL⟩

theorem code_arithmetic (l : List (Digits.Column d)) :
    ValidWord base P l ↔ ∃ k : Fin m→ℕ, ∀ j,base j+(∑ i,k i*P i j)=Digits.read l j := by
  rw [extend_iff]
  constructor
  · rintro ⟨a,hA⟩
    obtain ⟨z,hZ,hEq⟩ := (projection base P).mp hA
    have hV := (vector_exact P _ _ z).mp ((finite_iff base P _ _ z).mp hZ)
    refine ⟨Digits.read (z.map Prod.fst),fun j => ?_⟩
    have he := hV j
    rw [hEq,Digits.read_pad] at he
    simpa [forget,start,finish] using he
  · rintro ⟨k,hK⟩
    obtain ⟨n,l',rfl,hLen,hL,hK'⟩ := Digits.common_encoding l k
    let z := (Digits.encode (Digits.pad l n).length k).zip (Digits.pad l n)
    have hf : z.map Prod.fst=Digits.encode (Digits.pad l n).length k := List.map_fst_zip hLen.le
    have hs : z.map Prod.snd=Digits.pad l n := List.map_snd_zip hLen.ge
    have hV : Vpath P (forget (start base P)) z (forget (finish base P)) := by
      apply (vector_exact P _ _ z).mpr
      intro j
      rw [hf,hs,hL,hK']
      simpa [forget,start,finish] using hK j
    exact ⟨n,(projection base P).mpr ⟨z,(finite_iff base P _ _ z).mpr hV,hs⟩⟩

def periodMatrix {d : ℕ} (C : LinearCode (Fin d→ℕ)) : Params C.periods.length d :=
  fun i j => C.periods.get i j

theorem one_code (C : LinearCode (Fin d→ℕ)) (l : List (Digits.Column d)) :
    ValidWord C.base (periodMatrix C) l ↔ C.accepts (Digits.read l) := by
  rw [code_arithmetic,LinearCode.coeff_exact]
  constructor
  · rintro ⟨k,hK⟩
    refine ⟨k,funext fun j => ?_⟩
    simpa [coeffValue,periodMatrix,Finset.sum_apply,nsmul_eq_mul] using hK j
  · rintro ⟨k,hK⟩
    refine ⟨k,fun j => ?_⟩
    simpa [coeffValue,periodMatrix,Finset.sum_apply,nsmul_eq_mul] using congrFun hK j

end P13.Parikh.Projected
