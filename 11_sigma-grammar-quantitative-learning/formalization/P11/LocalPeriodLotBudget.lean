import P11.LocalPeriodCountLedger

/-! Explicit arithmetic for the initial window and the lot length.
The constants depend on the observer and the chosen idempotent
word, not on the ordinary grammar thickness or presentation. -/

namespace P11.FixedTyping.LocalPeriod

/-- Work in copies. A ready-cut height bound gives an integer lot
width without a division or a ceiling, since the inner threshold
is divisible by the base-word length. -/
theorem lot_budget {N T height H α J lot b r s C : ℕ}
    (hN : 0<N) (hT : 0<T) (hb : 0<b) (hh : height≤N*C)
    (hH : H=(2*height+1)*T) (hα : α=r*s*(H+3)+2)
    (hJ : J=b*α) (hlot : lot=(2*height+1)*α+1) :
    let F := 2*C+1
    let B := r*s*(F+3)+2
    0<J ∧ (2*height+1)*J<lot*b ∧
      H≤F*(N*T) ∧ J≤(b*B)*(N*T) ∧ lot≤(F*B+1)*(N^2*T) := by
  dsimp only
  let F := 2*C+1
  let B := r*s*(F+3)+2
  have hnT : 1≤N*T := Nat.mul_pos hN hT
  have hnnT : 1≤N^2*T := Nat.mul_pos (Nat.pow_pos hN) hT
  have h₂ : 2*height+1≤F*N := by
    calc
      _ ≤ 2*(N*C)+N := Nat.add_le_add (Nat.mul_le_mul_left _ hh) hN
      _ = _ := by dsimp only [F]; ring
  have h₃ : H≤F*(N*T) := by rw [hH,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h₂
  have h₄ : H+3≤(F+3)*(N*T) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add h₃ (Nat.le_mul_of_pos_right _ hnT)
  have h₅ : α≤B*(N*T) := by
    rw [hα]
    calc
      _ ≤ (r*s)*((F+3)*(N*T))+2*(N*T) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h₄) (Nat.le_mul_of_pos_right _ hnT)
      _ = _ := by dsimp only [B]; ring
  refine ⟨by rw [hJ,hα]; positivity,?_,h₃,?_,?_⟩
  · rw [hJ,hlot]
    have he : ((2*height+1)*α+1)*b=(2*height+1)*(b*α)+b := by ring
    omega
  · rw [hJ,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h₅
  · rw [hlot]
    calc
      _ ≤ (F*N)*(B*(N*T))+N^2*T :=
        Nat.add_le_add (Nat.mul_le_mul h₂ h₅) hnnT
      _ = _ := by ring

theorem density_of_lots {U lot n size q L : ℕ}
    (hlo : 0<lot) (hu : lot≤U) (hn : n=U/lot)
    (hgroup : n≤size*q) (hBudget : lot*q≤L) :
    0<n ∧ n*lot≤U ∧ U≤size*(2*L) := by
  have hPos : 0<n := by rw [hn]; exact (Nat.le_div_iff_mul_le hlo).mpr (by simpa using hu)
  have hfit : n*lot≤U := by rw [hn]; exact Nat.div_mul_le_self _ _
  have hCeil : U<(n+1)*lot := by
    rw [hn]
    exact (Nat.div_lt_iff_lt_mul hlo).mp (Nat.lt_succ_self _)
  refine ⟨hPos,hfit,?_⟩
  calc
    U ≤ (n+1)*lot := hCeil.le
    _ ≤ (2*n)*lot := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (2*(size*q))*lot := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgroup)
    _ = size*(2*(lot*q)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBudget)

/-- With this concrete eligibility constant, the prefix window fits
the complete code product and has enough starts for every greedy
stage. The density estimate is used only through its multiplicative
form U ≤ size*(F*P). -/
theorem ample_window {R m P F M : ℕ} (hm : 0<m) (hP : 0<P) (hF : 0<F)
    (hlarge : (4*F*(3*M+2))*m*P*3^m≤R) :
    let U := R/(4*m)
    0<U ∧ U+(m*2)*U≤R ∧ (F*P)*(3*M+2)*3^m≤U ∧
    ∀ size, U≤size*(F*P) → 2≤size ∧
      ∀ j<m, M*(1+2*3^j)<size := by
  let U := R/(4*m)
  let B := F*P
  have hh : 0<4*m := by positivity
  have hU : B*(3*M+2)*3^m≤U := by
    apply (Nat.le_div_iff_mul_le hh).mpr
    calc
      _ = (4*F*(3*M+2))*m*P*3^m := by dsimp only [B]; ring
      _ ≤ R := hlarge
  have hPos : 0<U := (show 0<B*(3*M+2)*3^m by dsimp only [B]; positivity).trans_le hU
  refine ⟨hPos,?_,hU,?_⟩
  · have he : U*(4*m)≤R := Nat.div_mul_le_self _ _
    have hb : 1+m*2≤4*m := by omega
    change U+(m*2)*U≤R
    calc
      _ = (1+m*2)*U := by ring
      _ ≤ (4*m)*U := Nat.mul_le_mul_right U hb
      _ ≤ R := by rwa [Nat.mul_comm]
  · intro size hd
    have hmul : ((3*M+2)*3^m)*B≤size*B := by
      rw [show ((3*M+2)*3^m)*B=B*(3*M+2)*3^m by ring]
      exact hU.trans hd
    have hs := Nat.le_of_mul_le_mul_right hmul (by dsimp only [B]; positivity)
    have hPow : 1≤3^m := Nat.succ_le_of_lt (by positivity)
    have hSize : 3*M+2≤size := (Nat.le_mul_of_pos_right _ hPow).trans hs
    refine ⟨by omega,?_⟩
    intro j hj
    have hExp : (3:ℕ)^j≤3^m := Nat.pow_le_pow_right (by decide) hj.le
    have he : 1+2*3^j≤3*3^m := by omega
    have hM := Nat.mul_le_mul_left M he
    have hGap : M*(3*3^m)<(3*M+2)*3^m := by
      rw [Nat.add_mul,←Nat.mul_assoc,Nat.mul_comm M 3]
      have hGap : 0<2*(3:ℕ)^m := by positivity
      omega
    exact (hM.trans_lt hGap).trans_le hs

end P11.FixedTyping.LocalPeriod
