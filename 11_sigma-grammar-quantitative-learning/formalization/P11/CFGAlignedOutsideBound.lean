import P11.AlignedOutsideGuards
import P11.CFGOutsideYieldBound
import P11.CFGReachableTrim
import P11.CFGSliceThickness

/-! Assemble the outside-ideal representative bound in a real
aligned block slice. The only forest input is a uniform bounded
prefix certificate, as furnished by the paper's cited theorem. -/

namespace P11.FixedTyping.AlignedBlocks

open FreeMonoid BinaryCFG BinaryCFG.LiteralExtension

variable {A N S : Type*} [Fintype N] [Finite A] [Semigroup S] [Fintype S] [DecidableEq S]
variable {G : BinaryCFG N A}

theorem aligned_outside_representative
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (sub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    {D E T r : ℕ} (hD : 0<D) (hDE : D≤E) (hr : 0<r)
    (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hT : 1≤T) (hshort : HasShort G T)
    (pre tail : List A) (hp : pre.length<E) (ht : tail.length<E)
    (depth : ℕ) (forest : ∀ w : List (Block A D), w≠[] →
      ForestPrefix (extendTyping (sliceTyping s hD)) depth w) :
    let H := trimReach (sliceGrammar G D pre tail)
    let N₁ := Nat.card (LiveLabel (sliceGrammar G D pre tail))
    let T₁ := sliceBound D E (Fintype.card N) T
    let P := manySentinelCost (Nat.card S) r (Fintype.card S+1) N₁ T₁
    let blk := extendTyping (sliceTyping s hD)
    ∀ X (p : H.Parse X), ¬liftedIdeal K (blk (ofList p.yield)) →
      ∃ w : List (Block A D), w≠[] ∧ blk (ofList w)=blk (ofList p.yield) ∧
        w.length≤outsideBound depth N₁ (Nat.card (WithOne S)) P ∧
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
  obtain ⟨tab⟩ := exists_pure_table blk hSub K (OutsideLetter hD s K) hT' hShort hr hpower
    (fun X hp => trimReach_reachable X hp) hg
  dsimp only
  intro X p hOut
  obtain ⟨Y,hY,⟨c⟩⟩ := trimReach_reachable X ⟨p⟩
  obtain ⟨w,hw,he,hl,hd⟩ := outside_word_representative tab (liftedIdeal_mul K)
    (pureFibre_of_aligned hD s K hF hnames) (wordSubst_extendTyping hSub)
    (by
      intro a ha
      have h : extendTyping blk (of a)=(blk (letter a) : WithOne S) :=
        extendTyping_pos blk (letter a)
      rw [h,← WithOne.coe_mul,(hg a ha).1])
    depth forest p hOut c hY
  refine ⟨w,hw,he,?_,?_⟩
  · simpa only [Nat.card_eq_fintype_card] using hl
  · have h := trimReach_lang Δ
    change WordDist Δ.lang (ofList p.yield) (ofList w)
    rwa [← h]

end P11.FixedTyping.AlignedBlocks
