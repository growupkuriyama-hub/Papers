import P11.LocalPeriodTransientRepresentative
import P11.LocalPeriodDegree
import P11.MinimumReduction
import P11.UniformIdempotentPower

/-! Degree 27 for transient types and degree 28 for arbitrary
types of the normalized grammar, from the revised local proof. -/

namespace P11.FixedTyping.LocalPeriod

open FreeMonoid BinaryCFG AlignedBlocks BinaryCFG.LiteralExtension

theorem transientCost_degree {D states r M N T Γ n₀ t₀ : ℕ}
    (hΓ : 1≤Γ) (hN : N≤n₀*Γ) (hT : T≤t₀*Γ^2) :
    let C := D*localPowerConstant D states r M*(n₀^17*t₀^5)
    transientCost D states r M N T≤(2*(states+1)*max D C+D)*Γ^27 := by
  dsimp only [transientCost]
  let P := N^3*T
  let Q := Γ^27
  let C := D*localPowerConstant D states r M*(n₀^17*t₀^5)
  have hQ : 1≤Q := Nat.succ_le_of_lt (Nat.pow_pos hΓ)
  have hL := local_degree_arithmetic hN hT
  have hB : D*(localPowerConstant D states r M*P*(N*P^2)^2) ≤ C*Q := by
    calc
      _ = (D*localPowerConstant D states r M)*(P*(N*P^2)^2) := by ring
      _ ≤ (D*localPowerConstant D states r M)*((n₀^17*t₀^5)*Q) := Nat.mul_le_mul_left _ hL
      _ = _ := by dsimp only [C]; ring
  have hmax : max D (D*(localPowerConstant D states r M*P*(N*P^2)^2))≤max D C*Q :=
    max_le ((Nat.le_mul_of_pos_right D hQ).trans (Nat.mul_le_mul_right _ (le_max_left ..)))
      (hB.trans (Nat.mul_le_mul_right _ (le_max_right ..)))
  calc
    _ ≤ (2*(states+1))*(max D C*Q)+D*Q :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hmax) (Nat.le_mul_of_pos_right _ hQ)
    _ = _ := by ring

/-- The only extra factor after the transient representation is the
minimal-ideal splice budget. All choices of width and exponent are
made before the grammar and hence before its size variables. -/
theorem all_representatives_degree_28
    {A S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : FibreCondition K s) (n₀ t₀ : ℕ) :
    ∃ C : ℕ, ∀ {N : Type*} [Fintype N] (G : BinaryCFG N A),
      PositiveWordSubst G.lang s → (∀ {X}, G.Parse X → G.Reach X) →
      ∀ T Γ, 1≤T → HasShort G T → 1≤Γ → Fintype.card N≤n₀*Γ → T≤t₀*Γ^2 →
      ∀ {X} (p : G.Parse X), ∃ w : List A, w≠[] ∧ w.length≤C*Γ^28 ∧
        extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
        WordDist G.lang (ofList p.yield) (ofList w) := by
  classical
  obtain ⟨D,hD,hnames⟩ := exists_common_width s onto
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  obtain ⟨r,hr,hid⟩ := exists_uniform_idempotent_power (WithOne S)
  let S₀ := Fintype.card S+1
  let M := Nat.card K.carrier
  let C₁ := 2*S₀*max D (D*localPowerConstant D (Fintype.card S) r M*(n₀^17*t₀^5))+D
  let C₂ := max t₀ C₁
  let Kc := 4*M^2*S₀
  refine ⟨(1+Kc*n₀)*C₂,?_⟩
  intro N _ G hSub hReach T Γ hT hShort hΓ hN hTh X p
  let B := max T (transientCost D (Fintype.card S) r M (Fintype.card N) T)
  let sh : ShortChoice G T := fun p => chooseShort hShort p
  have hPos : 1≤B := hT.trans (le_max_left ..)
  have hTB : HasShort G B := by
    intro Y q
    exact ⟨(sh q).val,(sh q).property.trans (le_max_left ..)⟩
  have hOut {Y : N} (q : Parse G Y) (hq : ¬liftedIdeal K (extendTyping s (ofList q.yield))) :
      ∃ w : List A, w≠[] ∧ w.length≤B ∧ extendTyping s (ofList w)=extendTyping s (ofList q.yield) ∧
        WordDist G.lang (ofList q.yield) (ofList w) := by
    obtain ⟨Z,hZ,⟨c⟩⟩ := hReach q
    obtain ⟨w,hw,hl,he,hd⟩ := transient_representative_by_local_period s K hF onto
      (wordSubst_extendTyping hSub) hD hr hT hnames hid sh c hZ q hq
    exact ⟨w,hw,hl.trans (le_max_right ..),he,hd⟩
  obtain ⟨Y,hY,⟨c⟩⟩ := hReach p
  obtain ⟨w,hw,hl,he,hd⟩ := minimum_reduction K s hSub hPos hTB hOut c hY p
  have h₂ : T≤t₀*Γ^27 := hTh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hΓ (by decide)))
  have hB : B≤C₂*Γ^27 := max_le
    (h₂.trans (Nat.mul_le_mul_right _ (le_max_left ..)))
    ((transientCost_degree (D:=D) (states:=Fintype.card S) (r:=r) (M:=M) hΓ hN hTh).trans
      (Nat.mul_le_mul_right _ (le_max_right ..)))
  have hFin := minimal_degree_arithmetic (a:=Kc) hΓ hN hB
  refine ⟨w,hw,hl.trans ?_,he,hd⟩
  change (1+4*M^2*(Fintype.card N*S₀))*B≤_
  have e : 4*M^2*(Fintype.card N*S₀)=Kc*Fintype.card N := by dsimp only [Kc]; ring
  rwa [e]

end P11.FixedTyping.LocalPeriod
