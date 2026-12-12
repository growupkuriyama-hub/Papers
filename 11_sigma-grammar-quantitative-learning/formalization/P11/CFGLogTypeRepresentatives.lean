import P11.CFGDirectRepresentative
import P11.CFGSentinelExplicitDegree

/-! Connect the explicit logarithmic sentinel bound to the original
positive CFG, using the one-product slice and intrinsic minimum
reduction. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension

open FreeMonoid
variable {N A S : Type*} {G : BinaryCFG N A}

/-- Turn the many-sentinel result into a simultaneous table of
short alternatives, with the same bound for all labels and letters. -/
theorem exists_pure_table_log [Fintype N] [DecidableEq N] [Semigroup S] [Finite S]
    (s : PosWord A →ₙ* S) (hsub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (eligible : A → Prop) {q T r : ℕ} (hT : 1≤T) (hshort : HasShort G T)
    (hr : 0<r) (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hreach : ∀ X, Nonempty (G.Parse X) →
      ∃ Y ∈ G.initial, Nonempty (ParseContext G X Y))
    (hletter : ∀ a, eligible a → s (letter a)*s (letter a)=s (letter a) ∧
      GuardHypothesis (extendTyping s) K a q) :
    Nonempty (PureTable G (extendTyping s) eligible
      (manySentinelCostLog (Nat.card S) r q (Fintype.card N) T)) := by
  classical
  let C := manySentinelCostLog (Nat.card S) r q (Fintype.card N) T
  let good (X : N) (a : A) := eligible a ∧ ∃ p : G.Parse X, p.Pure a
  have witness (X : N) (a : A) (ha : good X a) :
      ∃ j, 0<j ∧ j≤C ∧ ∃ p : G.Parse X, p.Pure a ∧
        WordDist G.lang (ofList p.yield) ((FreeMonoid.of a)^j) ∧
        extendTyping s (ofList p.yield)=extendTyping s ((FreeMonoid.of a)^j) := by
    obtain ⟨p,hp⟩ := ha.2
    obtain ⟨Y,hY,⟨c⟩⟩ := hreach X ⟨p⟩
    obtain ⟨he,hguard⟩ := hletter a ha.1
    have htype : extendTyping s (FreeMonoid.of a) = (s (letter a) : WithOne S) :=
      extendTyping_pos s (letter a)
    obtain ⟨j,hj,hC,hjtype,hwd⟩ :=
      many_sentinels_log hsub K htype he hT hshort hguard hr hpower c hY p hp
    have hid : (↑(s (letter a)) : WithOne S)*(s (letter a) : WithOne S)=s (letter a) := by
      rw [← WithOne.coe_mul,he]
    exact ⟨j,hj,hC,p,hp,hwd p hp,(p.pure_word_type (extendTyping s) htype hid hp).trans hjtype.symm⟩
  let pick (X : N) (a : A) : Option ℕ := if h : good X a then some (witness X a h).choose else none
  refine ⟨⟨pick,?_,?_⟩⟩
  · intro X a j h
    by_cases hgood : good X a
    · have he : (witness X a hgood).choose=j := Option.some.inj (by simpa [pick,hgood] using h)
      exact ⟨hgood.1,he ▸ (witness X a hgood).choose_spec⟩
    · simp [pick,hgood] at h
  · intro X a ha hp
    have hgood : good X a := ⟨ha,hp⟩
    exact ⟨_,dif_pos hgood⟩

end P11.FixedTyping.BinaryCFG.LiteralExtension

namespace P11.FixedTyping.AlignedBlocks

open FreeMonoid BinaryCFG BinaryCFG.LiteralExtension

variable {A N S : Type*} [Fintype N] [Finite A] [Semigroup S] [Fintype S] [DecidableEq S]
variable {G : BinaryCFG N A}

theorem aligned_outside_representative_log
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (sub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    {D E T r : ℕ} (hD : 0<D) (hDE : D≤E) (hr : 0<r)
    (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hT : 1≤T) (hshort : HasShort G T)
    (pre tail : List A) (hp : pre.length<E) (ht : tail.length<E) :
    let H := trimReach (sliceGrammar G D pre tail)
    let N₁ := Nat.card (LiveLabel (sliceGrammar G D pre tail))
    let T₁ := sliceBound D E (Fintype.card N) T
    let P := manySentinelCostLog (Nat.card S) r (Fintype.card S+1) N₁ T₁
    let blk := extendTyping (sliceTyping s hD)
    ∀ X (p : H.Parse X), ¬liftedIdeal K (blk (ofList p.yield)) →
      ∃ w : List (Block A D), w≠[] ∧ blk (ofList w)=blk (ofList p.yield) ∧
        w.length≤outsideBound (outsideRunCoverBound (Nat.card (WithOne S)) r) N₁ (Nat.card (WithOne S)) P ∧
        WordDist (sliceGrammar G D pre tail).lang (ofList p.yield) (ofList w) := by
  classical
  let Δ := sliceGrammar G D pre tail
  let H := trimReach Δ
  let blk := sliceTyping s hD
  let T₁ := sliceBound D E (Fintype.card N) T
  letI := Fintype.ofFinite (LiveLabel Δ)
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  letI := Classical.decEq (LiveLabel Δ)
  have hSub : PositiveWordSubst H.lang blk := by
    change PositiveWordSubst (trimReach Δ).lang blk
    rw [trimReach_lang]
    exact slice_substitutable G s hD sub
  have hT' : 1≤T₁ := by
    have he := Nat.le_max_left (4*E) ((1+2*(5*E)*(Fintype.card N)*((4*E+4)*D)^2)*T)
    change _ ≤ T₁ at he
    omega
  have hShort : HasShort H T₁ :=
    trimReach_short (slice_hasShort G hD hDE hp ht hT (fun p => chooseShort hshort p))
  have hg (a : Block A D) (ha : OutsideLetter hD s K a) :
      blk (letter a)*blk (letter a)=blk (letter a) ∧
        GuardHypothesis (extendTyping blk) K a (Fintype.card S+1) :=
    outside_letter_guard hD s onto K hF a ha
  obtain ⟨tab⟩ := exists_pure_table_log blk hSub K (OutsideLetter hD s K) hT' hShort hr hpower
    (fun X hp => trimReach_reachable X hp) hg
  dsimp only
  intro X p hOut
  obtain ⟨Y,hY,⟨c⟩⟩ := trimReach_reachable X ⟨p⟩
  have hPow (a : Block A D) :
      IsIdempotentElem ((wordValue (extendTyping blk) [a])^r) := by
    change IsIdempotentElem ((extendTyping blk (of a))^r)
    have he : extendTyping blk (of a) = (blk (letter a) : WithOne S) :=
      extendTyping_pos blk (letter a)
    rw [he]
    exact hpower (blk (letter a))
  let pieces := outsideRunCoverBound (Fintype.card (WithOne S)) r
  have hCover (w : List (Block A D)) (hout : ¬liftedIdeal K (wordValue (extendTyping blk) w)) :
      Nonempty (PieceCover (OutsideLetter hD s K) w pieces) :=
    outside_pieceCover_of_pureFibre (extendTyping blk) (liftedIdeal_mul K)
      (pureFibre_of_aligned hD s K hF hnames) hr hPow w hout
  obtain ⟨w,hw,he,hl,hd⟩ := outside_word_representative tab (wordSubst_extendTyping hSub)
    (by
      intro a ha
      have h : extendTyping blk (of a)=(blk (letter a) : WithOne S) :=
        extendTyping_pos blk (letter a)
      rw [h,← WithOne.coe_mul,(hg a ha).1])
    pieces hCover p hOut c hY
  refine ⟨w,hw,he,?_,?_⟩
  · simpa only [Nat.card_eq_fintype_card,pieces] using hl
  · have h := trimReach_lang Δ
    change WordDist Δ.lang (ofList p.yield) (ofList w)
    rwa [← h]

end P11.FixedTyping.AlignedBlocks

namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG BinaryCFG.LiteralExtension FreeMonoid
variable {N A S : Type*} [Fintype N] [Fintype A]
variable [Semigroup S] [Fintype S] [DecidableEq S] {G : BinaryCFG N A}

def logSliceCost (alphabet states r D N T : ℕ) : ℕ :=
  let n := N * sliceStateCap alphabet D ^ 2
  let t := sliceBound D D N T
  outsideBound (outsideRunCoverBound (states+1) r) n (states+1)
    (manySentinelCostLog states r (states+1) n t)

private theorem sentinel_log_cost_mono (states r q : ℕ) {n n' t t' : ℕ}
    (hn : n≤n') (ht : t≤t') :
    manySentinelCostLog states r q n t ≤ manySentinelCostLog states r q n' t' := by
  let U (N T : ℕ) := ((r-1)*N+1)*(N+2)*((2*q+1)*(N+2)*T)
  let P (N T : ℕ) := N*(N+2)*U N T
  have hu : U n t≤U n' t' := by dsimp [U]; gcongr
  have hp : P n t≤P n' t' := by dsimp [P]; gcongr
  unfold manySentinelCostLog
  dsimp only
  apply Nat.add_le_add (Nat.mul_le_mul_left _ hp)
  apply Finset.sum_le_sum
  intro B _
  unfold SharedSentinels.representativeCostLog
  dsimp only
  have he := Nat.mul_le_mul hn ht
  gcongr

theorem log_slice_rep_bound
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (sub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    {D T r : ℕ} (hD : 0<D) (hr : 0<r)
    (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hT : 1≤T) (hshort : HasShort G T) :
    DirectSliceRepBound G s K hD (logSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T) := by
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
  obtain ⟨w,hw,he,hl,hd⟩ := aligned_outside_representative_log s onto sub K hF hD
    (le_refl D) hr hpower hnames hT hshort pre tail hpre htail X p hout
  refine ⟨w,hw,he,hl.trans ?_,hd⟩
  have hS : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
  have hOS : Nat.card (WithOne S)=Fintype.card S+1 := by
    letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_option
  rw [hS,hOS]
  exact outside_cost_mono _ _ hN (sentinel_log_cost_mono _ _ _ hN (le_refl t))

/-- The main proof's outside-type representative step on the
positive binary interface, with the piece bound constructed
uniformly in the finite observer. -/
theorem log_raw_outside_representative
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
      w.length ≤ D*logSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T+D ∧
      WordDist G.lang (ofList p.yield) (ofList w) :=
  raw_outside_of_direct_slice_bound s K hD
    (log_slice_rep_bound s onto sub K hF hD hr hpower hnames hT hshort)
    sub c hY p hout

def logAllTypesCost (alphabet states r D N T idealSize : ℕ) : ℕ :=
  minimumCost N (states+1) idealSize
    (max T (D*logSliceCost alphabet states r D N T+D))

theorem log_all_type_representative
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
      w.length≤logAllTypesCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T
        (Nat.card K.carrier) ∧
      extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      WordDist G.lang (ofList p.yield) (ofList w) := by
  let C := D*logSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T+D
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
    obtain ⟨w,hw,he,hl,hd⟩ := log_raw_outside_representative s onto sub K hF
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
theorem log_all_type_representatives_fixed_typing
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (K : MinimalIdeal S) (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f) :
    ∃ r D : ℕ, 0<r ∧ 0<D ∧ ∀ {N : Type*} [Fintype N] (G : BinaryCFG N A),
      PositiveWordSubst G.lang s → (∀ {X}, G.Parse X → G.Reach X) →
      ∀ T, 1≤T → HasShort G T → ∀ {X} (p : G.Parse X),
      ∃ w : List A, w≠[] ∧
        w.length≤logAllTypesCost (Fintype.card A) (Fintype.card S) r D
          (Fintype.card N) T (Nat.card K.carrier) ∧
        extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
        WordDist G.lang (ofList p.yield) (ofList w) := by
  obtain ⟨D,hD,hn⟩ := exists_common_width s onto
  obtain ⟨r,hr,hR⟩ := exists_uniform_idempotent_exponent S
  refine ⟨r,D,hr,hD,?_⟩
  intro N _ G sub reduced T hT hshort X p
  exact log_all_type_representative s onto sub K hF hD hr hR hn hT hshort
    reduced p

/-- The representative theorem stated directly with the paper's bad
idempotent condition. The minimal ideal is constructed internally. -/
theorem log_all_type_representatives_of_bad_fibres [Nonempty S]
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : ∀ (e : S) (he : e*e=e),
      ¬(letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x) → CommFibre s e) :
    ∃ (K : MinimalIdeal S) (r D : ℕ), 0<r ∧ 0<D ∧
      ∀ {N : Type*} [Fintype N] (G : BinaryCFG N A),
        PositiveWordSubst G.lang s → (∀ {X}, G.Parse X → G.Reach X) →
        ∀ T, 1≤T → HasShort G T → ∀ {X} (p : G.Parse X),
        ∃ w : List A, w≠[] ∧
          w.length≤logAllTypesCost (Fintype.card A) (Fintype.card S) r D
            (Fintype.card N) T (Nat.card K.carrier) ∧
          extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
          WordDist G.lang (ofList p.yield) (ofList w) := by
  obtain ⟨K⟩ := MinimalIdeal.exists_of_finite (S := S)
  exact ⟨K, log_all_type_representatives_fixed_typing s onto K
    (fun e he hOut => hF e he (fun h => hOut ((K.allUnits_corner_iff he).mp h)))⟩

end P11.FixedTyping.AlignedBlocks
