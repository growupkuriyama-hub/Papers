import P13.PhysicalCounting.CountingFixedPrepared
import P13.PhysicalInitHandoff

/-! A configuration bound gives a polynomial accepting-witness time
bound without auditing the cost of all unsuccessful guesses. It works
with arbitrary prepared starts; no guessed path is assumed simple. -/
namespace P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph

theorem shorten_within_accept {q c n K : ℕ} (M : Program q c) (x : Fin n→Bool)
    (s : UnboundedState q n) (w : List (Fin c)) (hw : Within M x K s w)
    (h : read (unboundedStep M x) s w=none) :
    ∃ v, v.length+1≤size q n K ∧ Within M x K s v ∧ read (unboundedStep M x) s v=none := by
  letI : Fintype (State q n K) := Fintype.ofEquiv (Fin (size q n K)) (codec q n K)
  have hSize : Fintype.card (State q n K)=size q n K := by
    rw [←Fintype.card_congr (codec q n K),Fintype.card_fin]
  have hr : Reach (step (k:=K) M x) (truncate K s) accept := by
    refine ⟨w,?_⟩
    rw [within_replay M x hw,h]
    rfl
  obtain ⟨v,hv,hn⟩ := (reach_iff_short _ _ _).mp hr
  have hs : inside K s := by cases hw <;> assumption
  obtain ⟨hBound,hRead⟩ := finite_accepting_replay M x hs hv
  exact ⟨v,hn.trans_eq hSize,hBound,hRead⟩

end P11.Complexity.WorkTape

namespace P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape hiding size
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)
open TwoTrack.CommandLoop
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape

def preparedCap (N : ℕ) : ℕ := 2*(size-1+1+size*diagnosticRegisterWidth (Length.width N))+1

theorem prepared_cap_arithmetic (N : ℕ) :
    preparedCap N+1=2304*Length.width N+5890 := by
  simp [preparedCap,diagnosticRegisterWidth,stridePower,size]
  omega

private theorem length_width_power_le (N : ℕ) : 2^Length.width N≤2*(N+1) := by
  by_cases h0 : N=0
  · subst N
    decide
  · rw [Length.width,if_neg h0,pow_succ]
    have h := Nat.log2_self_le h0
    omega

private theorem length_width_le_linear (N : ℕ) : Length.width N≤N+1 := by
  by_cases he : N=0
  · simp [he,Length.width]
  · rw [Length.width,if_neg he]
    have hp : N.log2<2^N.log2 := Nat.lt_two_pow_self
    have hk : N.log2≤N := hp.le.trans (Nat.log2_self_le he)
    omega

def configurationCoefficient (a b q : ℕ) : ℕ := q*(2*((a+b)*2^(a+b)))+2

private theorem finite_configuration_polynomial (q N K a b : ℕ)
    (hK : K+1=a*Length.width N+b) :
    P11.Complexity.WorkTape.size q N K ≤
      configurationCoefficient a b q * (N+1)^(1+1+a) := by
  let U := N+1
  have hU : 1≤U := by omega
  have hP : 2^(K+1)≤2^(a+b)*U^a := by
    rw [hK,Nat.mul_comm a (Length.width N),pow_add,pow_mul]
    have hp := Nat.pow_le_pow_left (length_width_power_le N) a
    rw [mul_pow] at hp
    calc
      _ ≤ ((2:ℕ)^a*U^a)*2^b := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [pow_add]; ac_rfl
  have hN : N+2≤2*U := by omega
  have hL : 1≤U^(1+1+a) := Nat.one_le_pow _ _ hU
  have hS : K+1≤(a+b)*U := by
    rw [hK,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left a (length_width_le_linear N))
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left b hU)
  have h := Nat.mul_le_mul_left q (Nat.mul_le_mul hN (Nat.mul_le_mul hS hP))
  unfold P11.Complexity.WorkTape.size
  calc
    _ ≤ q*((2*U)*(((a+b)*U)*(2^(a+b)*U^a)))+2*U^(1+1+a) := by
      have hh := Nat.add_le_add h (show 2≤2*U^(1+1+a) by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hL)
      simpa only [Nat.add_assoc,Nat.reduceAdd] using hh
    _ = _ := by
      rw [configurationCoefficient, Nat.add_mul]
      rw [pow_add _ (1+1) a,pow_add _ 1 1,pow_one]
      generalize 2^(a+b)=big
      generalize U^a=power
      ring

theorem physical_prepared_polynomial_card (q N : ℕ) :
    P11.Complexity.WorkTape.size q N (preparedCap N) ≤
      configurationCoefficient 2304 5890 q * (N+1)^(1+1+2304) :=
  finite_configuration_polynomial q N (preparedCap N) 2304 5890 (prepared_cap_arithmetic N)

theorem short_fixed_prepared_test {n m w : ℕ} (d : Fin n→Fin m→Fin n)
    (hn : 0<n) (hm : 0<m) (hw : 0<w) (hs : n≤2^w)
    (hwEll : w≤Length.width (n*(m*w))+1)
    (t : ℕ→Symbol) (ws : List (Row size))
    (hLen : ws.length=diagnosticRegisterWidth (Length.width (n*(m*w))))
    (hVals : initialValues n m w ws)
    (hl : t (size-1)=marker) (hRows : Rows t (size-1+1) ws)
    (hr : t (size-1+1+size*diagnosticRegisterWidth (Length.width (n*(m*w))))=marker) :
    let N := n*(m*w)
    let x := raw hs d
    let start := encode (mapConfig (pc (0 : Fin 13)) (countingLayerAt layerLayout 0 (size-1) t))
    (∃ as, as.length+1 ≤
        configurationCoefficient 2304 5890 (controlSize (13*layerLayout.control)) * (N+1)^(1+1+2304) ∧
      Within fixedMachine x (preparedCap N) start as ∧ read (unboundedStep fixedMachine x) start as=none) ↔
      TableCondition d := by
  dsimp only
  have he := fixed_prepared_test d hn hm hw hs hwEll (Length.fits_width (n*(m*w)))
    (size-1) t ws hLen hVals hl hRows hr
  constructor
  · rintro ⟨as,_,hS,hA⟩
    exact he.mp ⟨as,hS,hA⟩
  · intro h
    obtain ⟨as,hS,hA⟩ := he.mpr h
    obtain ⟨v,hT,hB,hR⟩ := shorten_within_accept fixedMachine (raw hs d) _ as hS hA
    exact ⟨v,hT.trans (physical_prepared_polynomial_card _ _),hB,hR⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
