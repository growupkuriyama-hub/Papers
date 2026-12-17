import P11.CFGSentinelRepresentative
import P11.CFGShortReaching

/-! The complete many-sentinel lemma for the binary CFG interface.
The finite sum below has a number of summands and exponents fixed
by the observer alone. Its summands are explicit natural polynomials
in the grammar size/ordinary-thickness parameters. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid
open scoped BigOperators

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N}
variable [Fintype N] [DecidableEq N] [Semigroup S] [Finite S]

def manySentinelCost (stateCount r q N T : ℕ) : ℕ :=
  let U := ((r-1)*N+1)*(N+2)*((2*q+1)*(N+2)*T)
  let P := N*(N+2)*U
  2*P + ∑ B ∈ Finset.range (4*(stateCount+2)+1),
    SharedSentinels.representativeCost B P U T N (N*T)

omit [Fintype N] [DecidableEq N] in
private theorem SharedSentinels.group_size_bound {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U : ℕ} (v : SharedSentinels p s K e P U) :
    Nat.card (Corner v.type) ≤ Nat.card S :=
  Nat.card_le_card_of_injective (fun x : Corner v.type => x.val) Subtype.val_injective

private theorem cost_mono_exterior (B P U T N x y : ℕ) (h : x≤y) :
    SharedSentinels.representativeCost B P U T N x ≤
      SharedSentinels.representativeCost B P U T N y := by
  unfold SharedSentinels.representativeCost
  dsimp only
  gcongr

omit [Fintype N] [DecidableEq N] [Finite S] in
private theorem positive_pure_type {s : PosWord A →ₙ* S} {a : A} {e : S}
    (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e)
    {i : ℕ} (hi : 0 < i) : extendTyping s ((FreeMonoid.of a) ^ i) = (e : WithOne S) := by
  rw [map_pow,ha]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  clear hi
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,ih,← WithOne.coe_mul,he]

set_option maxHeartbeats 1200000 in
/-- For fixed finite typing and a fixed guard threshold, every
reachable label with a pure yield has a same-type positive pure
distribution representative with an explicit uniform polynomial bound.
The representative is not required to have a derivation at the label. -/
theorem many_sentinels
    {s : PosWord A →ₙ* S} (hsub : PositiveWordSubst G.lang s)
    (K : MinimalIdeal S) {a : A} {e : S}
    (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e)
    {q T : ℕ} (hT : 1≤T) (hshort : HasShort G T)
    (guard : GuardHypothesis (extendTyping s) K a q)
    {r : ℕ} (hr : 0 < r)
    (hi : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    (p : Parse G X) (hPure : p.Pure a) :
    ∃ j, 0<j ∧ j≤manySentinelCost (Nat.card S) r q (Fintype.card N) T ∧
      extendTyping s ((FreeMonoid.of a)^j) = (e : WithOne S) ∧
      ∀ t : Parse G X, t.Pure a → WordDist G.lang (ofList t.yield) ((FreeMonoid.of a)^j) := by
  let N₀ := Fintype.card N
  let U := ((r-1)*N₀+1)*(N₀+2)*((2*q+1)*(N₀+2)*T)
  let P := N₀*(N₀+2)*U
  let Bmax := 4*(Nat.card S+2)
  let E := N₀*T
  let a₀ := FreeMonoid.of a
  let short : ShortChoice G T := fun p => chooseShort hshort p
  obtain ⟨c',hc⟩ := c.exists_short_reaching short
  obtain ⟨p',hp⟩ := p.exists_pureBest hPure
  have hn : 0<p'.yield.length := List.length_pos_of_ne_nil p'.yield_ne_nil
  let budget := manySentinelCost (Nat.card S) r q N₀ T
  have hrep : ∃ j, 0<j ∧ j≤budget ∧ WordDist G.lang (a₀^p'.yield.length) (a₀^j) := by
    by_cases hsmall : p'.yield.length≤2*P
    · exact ⟨p'.yield.length,hn,hsmall.trans (Nat.le_add_right ..),WordDist.refl _⟩
    · obtain ⟨v⟩ := p'.exists_dense_shared_sentinels (extendTyping s) K ha he hT short guard hr hi hp
        (Nat.lt_of_not_ge hsmall)
      let B := 4*(v.anchorGroupSize+2)
      have hB : B≤Bmax := by
        have hh : v.anchorGroupSize≤Nat.card S := by
          unfold SharedSentinels.anchorGroupSize
          rw [K.card_units_corner v.type_idempotent v.type_minimal]
          exact v.group_size_bound
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hh _)
      obtain ⟨j,hj,hbound,hwd⟩ := v.representative_from_shared_sentinels hp ha he hsub short c' hy
      refine ⟨j,hj,hbound.trans ((cost_mono_exterior B P U T N₀ _ _ hc).trans ?_),hwd⟩
      have hm : B ∈ Finset.range (Bmax+1) := Finset.mem_range.mpr (by omega)
      let f i := SharedSentinels.representativeCost i P U T N₀ E
      have hs : f B ≤ ∑ i ∈ Finset.range (Bmax+1), f i :=
        Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hm
      exact hs.trans (Nat.le_add_left _ _)
  obtain ⟨j,hj,hbudget,hwd⟩ := hrep
  refine ⟨j,hj,hbudget,positive_pure_type ha he hj,?_⟩
  intro t ht
  have ht' : 0<t.yield.length := List.length_pos_of_ne_nil t.yield_ne_nil
  have htp : ofList t.yield = a₀^t.yield.length := allA_power ht
  have hpp : ofList p'.yield = a₀^p'.yield.length := allA_power hp.pure
  have hsame : WordDist G.lang (ofList t.yield) (ofList p'.yield) := by
    apply wordSubst_extendTyping hsub
    · rw [htp,hpp,positive_pure_type ha he ht',positive_pure_type ha he hn]
    · exact ⟨ofList c'.prefixWord,ofList c'.suffixWord,c'.plug_mem_lang hy t,c'.plug_mem_lang hy p'⟩
  exact hsame.trans (hpp.symm ▸ hwd)

end P11.FixedTyping.BinaryCFG
