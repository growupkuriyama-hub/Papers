import P11.CFGAllTypeRepresentatives
import P11.CFGDirectSliceFocus

/-! The one-product certificate of the manuscript. Its slice size
is linear in the original label count and its slice thickness is
linear in that count times the original thickness, with no prior
suffix-exposing product. -/

namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG BinaryCFG.LiteralExtension FreeMonoid
variable {N A S : Type*} [Fintype N] [Fintype A]
variable [Semigroup S] [Fintype S] [DecidableEq S] {G : BinaryCFG N A}

def directSliceCost (alphabet states r D N T : ℕ) : ℕ :=
  let n := N * sliceStateCap alphabet D ^ 2
  let t := sliceBound D D N T
  outsideBound (outsideRunCoverBound (states+1) r) n (states+1)
    (manySentinelCost states r (states+1) n t)

theorem direct_slice_rep_bound
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (sub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    {D T r : ℕ} (hD : 0<D) (hr : 0<r)
    (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hT : 1≤T) (hshort : HasShort G T) :
    DirectSliceRepBound G s K hD (directSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T) := by
  intro pre tail hpre htail
  dsimp only
  intro X p hout
  let H := sliceGrammar G D pre tail
  let qcap := sliceStateCap (Fintype.card A) D
  let n := Fintype.card N * qcap^2
  let t := sliceBound D D (Fintype.card N) T
  letI := Fintype.ofFinite (State D pre tail)
  have hQ : Fintype.card (State D pre tail)≤qcap := by
    apply (state_card_bound D pre tail).trans
    unfold qcap sliceStateCap
    omega
  have hN : Nat.card (LiveLabel H)≤n := by
    have h := Nat.card_le_card_of_injective (fun x : LiveLabel H => x.val) Subtype.val_injective
    apply h.trans
    rw [Nat.card_eq_fintype_card,LetterTransducer.Product.card_cells]
    exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hQ _)
  obtain ⟨w,hw,he,hl,hd⟩ := aligned_outside_representative s onto sub K hF hD
    (le_refl D) hr hpower hnames hT hshort pre tail hpre htail X p hout
  refine ⟨w,hw,he,hl.trans ?_,hd⟩
  have hS : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
  have hOS : Nat.card (WithOne S)=Fintype.card S+1 := by
    letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_option
  rw [hS,hOS]
  exact outside_cost_mono _ _ hN (sentinel_cost_mono _ _ _ hN (le_refl t))

/-- The main proof's outside-type representative step on the
positive binary interface, with the piece bound constructed
uniformly in the finite observer. -/
theorem direct_raw_outside_representative
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (sub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    {D T r : ℕ} (hD : 0<D) (hr : 0<r)
    (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hT : 1≤T) (hshort : HasShort G T)
    {X Y : N} (c : ParseContext G X Y) (hY : Y ∈ G.initial) (p : G.Parse X)
    (hout : ¬liftedIdeal K (extendTyping s (ofList p.yield))) :
    ∃ w : List A, w ≠ [] ∧ extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      w.length ≤ D*directSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T+D ∧
      WordDist G.lang (ofList p.yield) (ofList w) :=
  raw_outside_of_direct_slice_bound s K hD
    (direct_slice_rep_bound s onto sub K hF hD hr hpower hnames hT hshort)
    sub c hY p hout

def directAllTypesCost (alphabet states r D N T idealSize : ℕ) : ℕ :=
  minimumCost N (states+1) idealSize
    (max T (D*directSliceCost alphabet states r D N T+D))

theorem direct_all_type_representative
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
      w.length≤directAllTypesCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T
        (Nat.card K.carrier) ∧
      extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      WordDist G.lang (ofList p.yield) (ofList w) := by
  let C := D*directSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T+D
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
    obtain ⟨w,hw,he,hl,hd⟩ := direct_raw_outside_representative s onto sub K hF
      hD hr hpower hnames hT hshort c hZ v hv
    exact ⟨w,hw,hl.trans (le_max_right ..),he,hd⟩
  obtain ⟨Y,hY,⟨c⟩⟩ := reduced p
  exact minimum_reduction K s sub hT₀ short houtside c hY p

end P11.FixedTyping.AlignedBlocks

namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG BinaryCFG.LiteralExtension FreeMonoid
variable {A S : Type*} [Fintype A] [Semigroup S] [Fintype S] [DecidableEq S]

/-- Observer constants are chosen before the grammar. The piece
bound used in the outside step is proved, not a hypothesis. -/
theorem direct_all_type_representatives_fixed_typing
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (K : MinimalIdeal S) (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f) :
    ∃ r D : ℕ, 0<r ∧ 0<D ∧ ∀ {N : Type*} [Fintype N] (G : BinaryCFG N A),
      PositiveWordSubst G.lang s → (∀ {X}, G.Parse X → G.Reach X) →
      ∀ T, 1≤T → HasShort G T → ∀ {X} (p : G.Parse X),
      ∃ w : List A, w≠[] ∧
        w.length≤directAllTypesCost (Fintype.card A) (Fintype.card S) r D
          (Fintype.card N) T (Nat.card K.carrier) ∧
        extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
        WordDist G.lang (ofList p.yield) (ofList w) := by
  obtain ⟨D,hD,hn⟩ := exists_common_width s onto
  obtain ⟨r,hr,hR⟩ := exists_uniform_idempotent_exponent S
  refine ⟨r,D,hr,hD,?_⟩
  intro N _ G sub reduced T hT hshort X p
  exact direct_all_type_representative s onto sub K hF hD hr hR hn hT hshort
    reduced p

/-- The representative theorem stated directly with the paper's bad
idempotent condition. The minimal ideal is constructed internally. -/
theorem direct_all_type_representatives_of_bad_fibres [Nonempty S]
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : ∀ (e : S) (he : e*e=e),
      ¬(letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x) → CommFibre s e) :
    ∃ (K : MinimalIdeal S) (r D : ℕ), 0<r ∧ 0<D ∧
      ∀ {N : Type*} [Fintype N] (G : BinaryCFG N A),
        PositiveWordSubst G.lang s → (∀ {X}, G.Parse X → G.Reach X) →
        ∀ T, 1≤T → HasShort G T → ∀ {X} (p : G.Parse X),
        ∃ w : List A, w≠[] ∧
          w.length≤directAllTypesCost (Fintype.card A) (Fintype.card S) r D
            (Fintype.card N) T (Nat.card K.carrier) ∧
          extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
          WordDist G.lang (ofList p.yield) (ofList w) := by
  obtain ⟨K⟩ := MinimalIdeal.exists_of_finite (S := S)
  exact ⟨K, direct_all_type_representatives_fixed_typing s onto K
    (fun e he hOut => hF e he (fun h => hOut ((K.allUnits_corner_iff he).mp h)))⟩

end P11.FixedTyping.AlignedBlocks
