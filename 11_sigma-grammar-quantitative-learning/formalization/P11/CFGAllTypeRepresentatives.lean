import P11.MinimumReduction
import P11.CFGRawOutsideBound

/-! Join the previously verified aligned-slice bound to the intrinsic
minimal-ideal reduction. The result is at every original raw label
of a reduced positive binary display, with one uniform bound. -/

namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG BinaryCFG.LiteralExtension FreeMonoid

variable {N A S : Type*} [Fintype N] [Fintype A]
variable [Semigroup S] [Fintype S] [DecidableEq S] {G : BinaryCFG N A}

def allTypesCost (alphabet states r D N T depth idealSize : ℕ) : ℕ :=
  minimumCost N (states+1) idealSize
    (max T (D*rawSliceCost alphabet states r D N T depth+D))

theorem all_type_representative_of_forests
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (sub : PositiveWordSubst G.lang s) (K : MinimalIdeal S)
    (hF : ∀ f, f*f=f → f ∉ K.carrier → CommFibre s f)
    {D T r : ℕ} (hD : 0<D) (hr : 0<r)
    (hpower : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (hnames : ∀ e, e*e=e → ∃ a : Block A D, sliceTyping s hD (letter a)=e)
    (hT : 1≤T) (hshort : HasShort G T)
    (reduced : ∀ {X}, G.Parse X → G.Reach X)
    (depth : ℕ) (forest : ∀ w : List (Block A D), w≠[] →
      ForestPrefix (extendTyping (sliceTyping s hD)) depth w)
    {X : N} (p : G.Parse X) :
    ∃ w : List A, w ≠ [] ∧
      w.length≤allTypesCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T depth
        (Nat.card K.carrier) ∧
      extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
      WordDist G.lang (ofList p.yield) (ofList w) := by
  let C := D*rawSliceCost (Fintype.card A) (Fintype.card S) r D (Fintype.card N) T depth+D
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
    obtain ⟨w,hw,he,hl,hd⟩ := raw_outside_representative_of_forests s onto sub K hF
      hD hr hpower hnames hT hshort depth forest c hZ v hv
    exact ⟨w,hw,hl.trans (le_max_right ..),he,hd⟩
  obtain ⟨Y,hY,⟨c⟩⟩ := reduced p
  exact minimum_reduction K s sub hT₀ short houtside c hY p

end P11.FixedTyping.AlignedBlocks
