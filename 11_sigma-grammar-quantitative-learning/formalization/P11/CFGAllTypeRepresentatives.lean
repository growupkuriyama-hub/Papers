import P11.MinimumReduction
import P11.CFGRawOutsideBound

/-! Join the previously verified aligned-slice bound to the intrinsic
minimal-ideal reduction. The result is at every original raw label
of a reduced positive binary display, with one uniform bound. -/

namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG BinaryCFG.LiteralExtension FreeMonoid

variable {N A S : Type*} [Fintype N] [Fintype A]
variable [Semigroup S] [Fintype S] [DecidableEq S] {G : BinaryCFG N A}

def allTypesCost (alphabet states r D N T idealSize : ℕ) : ℕ :=
  minimumCost N (states+1) idealSize
    (max T (D*rawSliceCost alphabet states r D N T+D))

theorem all_type_representative
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (sub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    {D T r : ℕ} (hD : 0<D) (hr : 0<r)
    (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hT : 1≤T) (hshort : HasShort G T)
    (reduced : ∀ {X}, G.Parse X → G.Reach X)
    {X : N} (p : G.Parse X) :
    ∃ w : List A, w ≠ [] ∧
      w.length≤allTypesCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T
        (Nat.card K.carrier) ∧
      extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      WordDist G.lang (ofList p.yield) (ofList w) := by
  let C := D*rawSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T+D
  let T₀ := max T C
  have hT₀ : 1≤T₀ := hT.trans (le_max_left ..)
  have short : HasShort G T₀ := by
    intro X p
    obtain ⟨q,hq⟩ := hshort p
    exact ⟨q,hq.trans (le_max_left ..)⟩
  have houtside {Y : N} (v : G.Parse Y) (hv : ¬liftedIdeal K (extendTyping s (ofList v.yield))) :
      ∃ w : List A, w≠[] ∧ w.length≤T₀ ∧ extendTyping s (ofList w)=extendTyping s (ofList v.yield) ∧
        WordDist G.lang (ofList v.yield) (ofList w) := by
    obtain ⟨Z,hZ,⟨c⟩⟩ := reduced v
    obtain ⟨w,hw,he,hl,hd⟩ := raw_outside_representative s onto sub K hF
      hD hr hpower hnames hT hshort c hZ v hv
    exact ⟨w,hw,hl.trans (le_max_right ..),he,hd⟩
  obtain ⟨Y,hY,⟨c⟩⟩ := reduced p
  exact minimum_reduction K s sub hT₀ short houtside c hY p

end P11.FixedTyping.AlignedBlocks

namespace P11.FixedTyping.AlignedBlocks

open FreeMonoid
open scoped BigOperators

/-- One exponent for the whole finite observer, with no assumption
that its elements are already in groups. -/
theorem exists_uniform_idempotent_exponent (S : Type*) [Semigroup S] [Fintype S] :
    ∃ r : ℕ, 0<r ∧ ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r := by
  classical
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  choose n hn he using fun x : S => exists_pos_idempotent_pow (x : WithOne S)
  let r := ∏ x : S,n x
  have hr : 0<r := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun x _ => (hn x).ne'))
  refine ⟨r,hr,?_⟩
  intro x
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ x)
  change r=n x*k at hk
  rw [hk,pow_mul]
  exact (show IsIdempotentElem ((x : WithOne S)^(n x)) from he x).pow k

end P11.FixedTyping.AlignedBlocks

namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG BinaryCFG.LiteralExtension FreeMonoid
variable {A S : Type*} [Fintype A] [Semigroup S] [Fintype S] [DecidableEq S]

/-- Observer constants are chosen before the grammar. The piece
bound used in the outside step is proved, not a hypothesis. -/
theorem all_type_representatives_fixed_typing
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (K : MinimalIdeal S) (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f) :
    ∃ r D : ℕ, 0<r ∧ 0<D ∧ ∀ {N : Type*} [Fintype N] (G : BinaryCFG N A),
      PositiveWordSubst G.lang s → (∀ {X}, G.Parse X → G.Reach X) →
      ∀ T, 1≤T → HasShort G T → ∀ {X} (p : G.Parse X),
      ∃ w : List A, w≠[] ∧
        w.length≤allTypesCost (Fintype.card A) (Fintype.card S) r D
          (Fintype.card N) T (Nat.card K.carrier) ∧
        extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
        WordDist G.lang (ofList p.yield) (ofList w) := by
  obtain ⟨D,hD,hn⟩ := exists_common_width s onto
  obtain ⟨r,hr,hR⟩ := exists_uniform_idempotent_exponent S
  refine ⟨r,D,hr,hD,?_⟩
  intro N _ G sub reduced T hT hshort X p
  exact all_type_representative s onto sub K hF hD hr hR hn hT hshort
    reduced p

/-- The representative theorem stated directly with the paper's bad
idempotent condition. The minimal ideal is constructed internally. -/
theorem all_type_representatives_of_bad_fibres [Nonempty S]
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : ∀ (e : S) (he : e*e=e),
      ¬(letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x) → CommFibre s e) :
    ∃ (K : MinimalIdeal S) (r D : ℕ), 0<r ∧ 0<D ∧
      ∀ {N : Type*} [Fintype N] (G : BinaryCFG N A),
        PositiveWordSubst G.lang s → (∀ {X}, G.Parse X → G.Reach X) →
        ∀ T, 1≤T → HasShort G T → ∀ {X} (p : G.Parse X),
        ∃ w : List A, w≠[] ∧
          w.length≤allTypesCost (Fintype.card A) (Fintype.card S) r D
            (Fintype.card N) T (Nat.card K.carrier) ∧
          extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
          WordDist G.lang (ofList p.yield) (ofList w) := by
  obtain ⟨K⟩ := MinimalIdeal.exists_of_finite (S := S)
  exact ⟨K, all_type_representatives_fixed_typing s onto K
    (fun e he hOut => hF e he (fun h => hOut ((K.allUnits_corner_iff he).mp h)))⟩

end P11.FixedTyping.AlignedBlocks
