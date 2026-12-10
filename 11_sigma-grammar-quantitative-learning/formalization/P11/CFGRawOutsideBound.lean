import P11.CFGRawOutsideTransport
import P11.CFGProductSize
import Mathlib.Algebra.BigOperators.Fin

/-! Uniformity across all literal fringes and all exterior contexts.
Every cost is a polynomial of the raw label count and ordinary
thickness with the observer, alphabet, block width and depth fixed. -/

namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG BinaryCFG.LiteralExtension FreeMonoid
variable {N A S : Type*} [Fintype N] [Fintype A]
variable [Semigroup S] [Fintype S] [DecidableEq S] {G : BinaryCFG N A}

open scoped BigOperators

def sliceStateCap (alphabet D : ℕ) : ℕ :=
  2*D + ∑ j : Fin D, alphabet^j.val

def splitLabelCap (alphabet D N : ℕ) : ℕ :=
  N + (N*(2*D+1)^2 + (alphabet+D))

def splitThickness (D N T : ℕ) : ℕ :=
  max (sliceBound 1 D N T) (max T D)

def rawSliceCost (alphabet states r D N T depth : ℕ) : ℕ :=
  let n := splitLabelCap alphabet D N * sliceStateCap alphabet D ^ 2
  let t := sliceBound D D (splitLabelCap alphabet D N) (splitThickness D N T)
  outsideBound depth n (states+1) (manySentinelCost states r (states+1) n t)

private theorem slice_mono (D E : ℕ) {n n' t t' : ℕ} (hn : n≤n') (ht : t≤t') :
    sliceBound D E n t ≤ sliceBound D E n' t' := by
  unfold sliceBound
  gcongr

private theorem rep_cost_mono (B : ℕ) {P P' U U' T T' N N' E E' : ℕ}
    (hp : P≤P') (hu : U≤U') (ht : T≤T') (hn : N≤N') (he : E≤E') :
    SharedSentinels.representativeCost B P U T N E ≤
      SharedSentinels.representativeCost B P' U' T' N' E' := by
  unfold SharedSentinels.representativeCost
  dsimp only
  gcongr

private theorem sentinel_cost_mono (states r q : ℕ) {n n' t t' : ℕ}
    (hn : n≤n') (ht : t≤t') :
    manySentinelCost states r q n t ≤ manySentinelCost states r q n' t' := by
  let U (N T : ℕ) := ((r-1)*N+1)*(N+2)*((2*q+1)*(N+2)*T)
  let P (N T : ℕ) := N*(N+2)*U N T
  have hu : U n t≤U n' t' := by dsimp [U]; gcongr
  have hp : P n t≤P n' t' := by dsimp [P]; gcongr
  unfold manySentinelCost
  dsimp only
  apply Nat.add_le_add (Nat.mul_le_mul_left _ hp)
  exact Finset.sum_le_sum (fun B _ => rep_cost_mono B hp hu ht hn (Nat.mul_le_mul hn ht))

private theorem outside_cost_mono (depth types : ℕ) {n n' p p' : ℕ} (hn : n≤n')
    (hp : p≤p') : outsideBound depth n types p ≤ outsideBound depth n' types p' := by
  unfold outsideBound
  gcongr

private theorem split_label_card {D : ℕ} {rem : List A} (hr : rem.length < D)
    [Fintype (SuffixAugment.Label N rem)] :
    Fintype.card (SuffixAugment.Label N rem) ≤
      splitLabelCap (Fintype.card A) D (Fintype.card N) := by
  letI := Fintype.ofFinite (State 1 ([] : List A) rem)
  classical
  rw [← Nat.card_eq_fintype_card]
  simp only [SuffixAugment.Label,SuffixAugment.Core,LetterTransducer.Cell,
    LiteralSuffix.Label,Nat.card_sum,Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,splitLabelCap,pow_two]
  have h := state_card_bound 1 ([] : List A) rem
  simp only [List.length_nil,Fin.sum_univ_one,pow_zero,Fin.val_zero] at h
  have h' : Fintype.card (State 1 ([] : List A) rem)≤2*D+1 := by omega
  have haux : rem.length+1≤D := by omega
  gcongr

theorem slice_rep_bound_of_forests
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (sub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    {D T r : ℕ} (hD : 0<D) (hr : 0<r)
    (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hT : 1≤T) (hshort : HasShort G T)
    (depth : ℕ) (forest : ∀ w : List (Block A D), w≠[] →
      ForestPrefix (extendTyping (sliceTyping s hD)) depth w) :
    SliceRepBound G s K hD (rawSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T depth) := by
  intro pre tail rem hpre htail hrem
  dsimp only
  intro X p hout
  let G' := SuffixAugment.grammar G rem
  let N' := SuffixAugment.Label N rem
  let H := sliceGrammar G' D pre tail
  let ncap := splitLabelCap (Fintype.card A) D (Fintype.card N)
  let qcap := sliceStateCap (Fintype.card A) D
  let n := ncap*qcap^2
  let T' := splitThickness D (Fintype.card N) T
  let t := sliceBound D D ncap T'
  letI : Fintype N' := Fintype.ofFinite _
  letI := Fintype.ofFinite (State D pre tail)
  have hN' : Fintype.card N'≤ncap := split_label_card hrem
  have hQ : Fintype.card (State D pre tail)≤qcap := by
    apply (state_card_bound D pre tail).trans
    unfold qcap sliceStateCap
    omega
  have hN : Nat.card (LiveLabel H)≤n := by
    have h := Nat.card_le_card_of_injective (fun x : LiveLabel H => x.val) Subtype.val_injective
    apply h.trans
    rw [Nat.card_eq_fintype_card,LetterTransducer.Product.card_cells]
    exact Nat.mul_le_mul hN' (Nat.pow_le_pow_left hQ _)
  have hT' : 1≤T' := hT.trans (le_max_of_le_right (le_max_left ..))
  have hsub' : PositiveWordSubst G'.lang s := SuffixAugment.language_eq G rem ▸ sub
  have short' : HasShort G' T' := SuffixAugment.hasShort hrem hT hshort
  obtain ⟨w,hw,he,hl,hd⟩ := aligned_outside_representative s onto hsub' K hF hD
    (le_refl D) hr hpower hnames hT' short' pre tail hpre htail depth forest X p hout
  refine ⟨w,hw,he,hl.trans ?_,hd⟩
  have hThickness : sliceBound D D (Fintype.card N') T'≤t :=
    slice_mono D D hN' le_rfl
  have hS : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
  have hOS : Nat.card (WithOne S)=Fintype.card S+1 := by
    letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_option
  rw [hS,hOS]
  exact outside_cost_mono depth _ hN (sentinel_cost_mono _ _ _ hN hThickness)

/-- The main proof's outside-type representative step on the
positive binary interface. Forest existence remains a premise;
no local presentation or finite test replaces that theorem. -/
theorem raw_outside_representative_of_forests
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (sub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    {D T r : ℕ} (hD : 0<D) (hr : 0<r)
    (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hT : 1≤T) (hshort : HasShort G T)
    (depth : ℕ) (forest : ∀ w : List (Block A D), w≠[] →
      ForestPrefix (extendTyping (sliceTyping s hD)) depth w)
    {X Y : N} (c : ParseContext G X Y) (hY : Y ∈ G.initial) (p : G.Parse X)
    (hout : ¬liftedIdeal K (extendTyping s (ofList p.yield))) :
    ∃ w : List A, w ≠ [] ∧ extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      w.length ≤ D*rawSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T depth+D ∧
      WordDist G.lang (ofList p.yield) (ofList w) :=
  raw_outside_of_slice_bound s K hD
    (slice_rep_bound_of_forests s onto sub K hF hD hr hpower hnames hT hshort depth forest)
    sub c hY p hout

end P11.FixedTyping.AlignedBlocks
