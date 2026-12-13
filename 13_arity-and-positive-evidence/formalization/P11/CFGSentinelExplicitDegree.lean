import P11.CFGLogSentinel
import Mathlib.Tactic.Ring

/-! Explicit degree accounting for the sentinel bound. Constants
depending on the observer, alphabet or block width are coefficients,
not extra powers of the grammar-size budget. -/
namespace P11.FixedTyping.BinaryCFG

open SharedSentinels

private abbrev Cost := ℕ → ℕ → ℕ

def HasDegree (f : ℕ → ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ c : ℕ, ∀ n t, f n t ≤ c*(n+t+2)^d

namespace HasDegree

private theorem widen {f : Cost} {i j : ℕ} (h : HasDegree f i) (hij : i ≤ j) :
    HasDegree f j := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun n t => (hc n t).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) hij))⟩

private theorem const (c : ℕ) : HasDegree (fun _ _ => c) 0 := ⟨c,by simp⟩

private theorem count : HasDegree (fun n _ => n) 1 := ⟨1,by intro n t; simp; omega⟩

private theorem thick : HasDegree (fun _ t => t) 1 := ⟨1,by intro n t; simp; omega⟩

private theorem add {f g : Cost} {d : ℕ} (hf : HasDegree f d) (hg : HasDegree g d) :
    HasDegree (fun n t => f n t+g n t) d := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun n t => (Nat.add_le_add (ha n t) (hb n t)).trans_eq (add_mul ..).symm⟩

private theorem mul {f g : Cost} {d e : ℕ} (hf : HasDegree f d) (hg : HasDegree g e) :
    HasDegree (fun n t => f n t*g n t) (d+e) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a*b,fun n t => (Nat.mul_le_mul (ha n t) (hb n t)).trans_eq ?_⟩
  rw [pow_add]
  ac_rfl

private theorem scale (a : ℕ) {f : Cost} {d : ℕ} (hf : HasDegree f d) :
    HasDegree (fun n t => a*f n t) d := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨a*c,fun n t => (Nat.mul_le_mul_left _ (hc n t)).trans_eq (Nat.mul_assoc ..).symm⟩

private theorem plus (a : ℕ) {f : Cost} {d : ℕ} (hf : HasDegree f d) :
    HasDegree (fun n t => f n t+a) d :=
  hf.add ((const a).widen (Nat.zero_le _))

private theorem power (k : ℕ) {f : Cost} {d : ℕ} (hf : HasDegree f d) :
    HasDegree (fun n t => f n t^k) (d*k) := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨c^k,fun n t => (Nat.pow_le_pow_left (hc n t) k).trans_eq ?_⟩
  rw [pow_mul,mul_pow]

private theorem sum {ι : Type*} (s : Finset ι) {f : ι → Cost} {d : ℕ}
    (h : ∀ i, HasDegree (f i) d) : HasDegree (fun n t => ∑ i ∈ s, f i n t) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const 0).widen (Nat.zero_le d)
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

end HasDegree

private theorem representativeCostLog_degree (B ell r q : ℕ) (hell : 1 ≤ ell) :
    let U (N T : ℕ) := ((r-1)*N+1)*(N+2)*((2*q+1)*(N+2)*T)
    let P (N T : ℕ) := N*(N+2)*U N T
    HasDegree (fun n t => representativeCostLog B ell (P n t) (U n t) t n (n*t))
      (8*(41+12*ell)*ell+6+6*ell) := by
  dsimp only
  let U (N T : ℕ) := ((r-1)*N+1)*(N+2)*((2*q+1)*(N+2)*T)
  let P (N T : ℕ) := N*(N+2)*U N T
  let L (n t : ℕ) := (B+2)*(2*U n t)+(B+1)*(2*n*t)+2*P n t
  let F (n t : ℕ) := n*(B^2*(B*P n t)^ell+2*P n t)*L n t+(B*(B*P n t)^ell+2*P n t)
  let R (n t : ℕ) := 4+n*(n*t+4*P n t+n*L n t+F n t+1)^2*(n*L n t+1)^2*(n+1)
  have hNT : HasDegree (fun n t => n*t) 2 := HasDegree.count.mul HasDegree.thick
  have hU : HasDegree U 4 :=
    (((HasDegree.count.scale (r-1)).plus 1).mul (HasDegree.count.plus 2)).mul
      (((HasDegree.count.plus 2).scale (2*q+1)).mul HasDegree.thick)
  have hP : HasDegree P 6 := (HasDegree.count.mul (HasDegree.count.plus 2)).mul hU
  have hL : HasDegree L 6 := by
    have p := ((hU.scale 2).scale (B+2)).widen (show 4 ≤ 6 by decide)
    have q := ((HasDegree.count.scale 2).mul HasDegree.thick).scale (B+1)
    exact (p.add (q.widen (by decide))).add (hP.scale 2)
  have hBP : HasDegree (fun n t => (B*P n t)^ell) (6*ell) := (hP.scale B).power ell
  have hF : HasDegree F (7+6*ell) := by
    have h : 6 ≤ 6*ell := by omega
    have h1 := (hBP.scale (B^2)).add ((hP.scale 2).widen h)
    have h2 := (hBP.scale B).add ((hP.scale 2).widen h)
    have h3 := (HasDegree.count.mul h1).mul hL
    have h4 : HasDegree _ (7+6*ell) := h3.widen (by omega)
    exact h4.add (h2.widen (by omega))
  have hNL : HasDegree (fun n t => n*L n t) 7 := HasDegree.count.mul hL
  have hRd : HasDegree (fun n t => n*t+4*P n t+n*L n t+F n t+1) (7+6*ell) :=
    (((hNT.widen (by omega)).add ((hP.scale 4).widen (by omega))).add
      (hNL.widen (by omega))).add hF |>.plus 1
  have hR : HasDegree R (41+12*ell) := by
    have htmp := ((HasDegree.count.mul (hRd.power 2)).mul ((hNL.plus 1).power 2)).mul
      (HasDegree.count.plus 1)
    have hc := (HasDegree.const 4).widen (show 0 ≤ 41+12*ell by omega)
    exact hc.add (htmp.widen (by omega))
  change HasDegree (fun n t => 8*B^8*(2*P n t)*(B*P n t)^ell*R n t^(8*ell)+4*P n t) _
  have hmain := (((hP.scale 2).scale (8*B^8)).mul hBP).mul (hR.power (8*ell))
  have hn : (6+6*ell)+(41+12*ell)*(8*ell) ≤ 8*(41+12*ell)*ell+6+6*ell := by
    rw [show (41+12*ell)*(8*ell) = 8*(41+12*ell)*ell by ring]
    omega
  exact (hmain.widen hn).add ((hP.scale 4).widen (by omega))

def manuscriptSentinelDegree (states : ℕ) : ℕ :=
  let ell := Nat.clog 2 (4*(states+2))
  8*(41+12*ell)*ell+6+6*ell

/-- The actual estimate from the logarithmic-scale proof meets the
degree stated in the appendix, for all grammar sizes and thicknesses. -/
theorem manySentinelCostLog_degree (states r q : ℕ) :
    HasDegree (manySentinelCostLog states r q) (manuscriptSentinelDegree states) := by
  let ell := Nat.clog 2 (4*(states+2))
  have hell : 1 ≤ ell := by
    have h := Nat.le_pow_clog (by decide : 1<2) (4*(states+2))
    by_contra hn
    have he : ell = 0 := by omega
    change 4*(states+2) ≤ 2^ell at h
    rw [he,pow_zero] at h
    omega
  have hsum := HasDegree.sum (Finset.range (4*(states+2)+1))
    (fun B => representativeCostLog_degree B ell r q hell)
  have hP₂ := ((HasDegree.count.mul (HasDegree.count.plus 2)).mul
    ((((HasDegree.count.scale (r-1)).plus 1).mul (HasDegree.count.plus 2)).mul
      (((HasDegree.count.plus 2).scale (2*q+1)).mul HasDegree.thick))).scale 2
  exact (hP₂.widen (show 6 ≤ 8*(41+12*ell)*ell+6+6*ell by omega)).add hsum

end P11.FixedTyping.BinaryCFG
