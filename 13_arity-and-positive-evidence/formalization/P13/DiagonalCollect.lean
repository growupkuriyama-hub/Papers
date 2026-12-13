import P13.OneHolePowers

/-! The collecting algebra of Appendix degree, Step 5. The
distances are arbitrary observed distances, not multiples of
the minimum. The one protected prefix of length p suffices. -/
namespace P13.OneHole
open P11.FixedTyping

variable {W : Type*} [Monoid W] {L : Set W}

def collectedBatch (a w : W) (p : ℕ) (ds : List ℕ) : W :=
  ds.foldl (fun z d => z*a^(d-p)*w) (a^p*w)

theorem collect_shift (a w : W) {p u d j : ℕ} (hu : p≤u) (hd : p≤d)
    (hP : WordDist L (w*a^p) (a^p*w)) (hD : WordDist L (w*a^d) (a^d*w)) :
    WordDist L (a^u*w^j*a^(d-p)*w) (a^(u+(d-p))*w^(j+1)) := by
  have h1 : WordDist L (a^p*w^j) (w^j*a^p) := hP.symm.power_commute j
  have h2 : WordDist L (w^j*a^d) (a^d*w^j) := (hD.symm.power_commute j).symm
  have he : a^p*a^(d-p)=a^d := by rw [←pow_add,Nat.add_sub_of_le hd]
  have hMove : WordDist L (a^p*w^j*a^(d-p)) (a^d*w^j) :=
    ((h1.append_right _).trans (by
      rw [mul_assoc,he]
      exact WordDist.refl _)).trans h2
  have hOld : a^u*w^j*a^(d-p)*w=a^(u-p)*(a^p*w^j*a^(d-p))*w := by
    simp only [←mul_assoc,←pow_add,Nat.sub_add_cancel hu]
  have hNew : a^(u-p)*(a^d*w^j)*w=a^(u+(d-p))*w^(j+1) := by
    have hj : u-p+d=u+(d-p) := by omega
    simp only [pow_succ,←mul_assoc,←pow_add,hj]
  rw [hOld,←hNew]
  exact (hMove.append_left _).append_right _

theorem collect_batch (a w : W) (p : ℕ) (ds : List ℕ)
    (hP : WordDist L (w*a^p) (a^p*w))
    (hd : ∀ d∈ds, p≤d ∧ WordDist L (w*a^d) (a^d*w)) :
    WordDist L (collectedBatch a w p ds)
      (a^(p+(ds.map (·-p)).sum)*w^(ds.length+1)) := by
  induction ds using List.reverseRecOn with
  | nil =>
    simp only [collectedBatch,List.foldl_nil,List.map_nil,List.sum_nil,Nat.add_zero,List.length_nil,Nat.zero_add,pow_one]
    exact WordDist.refl (L:=L) (a^p*w)
  | append_singleton ds d ih =>
    have hh := hd d (List.mem_append_right _ List.mem_cons_self)
    have hOld := ih (fun d hd' => hd d (List.mem_append_left _ hd'))
    have hStep := collect_shift a w (u:=p+(ds.map (·-p)).sum) (Nat.le_add_right p _) hh.1 hP hh.2
      (j:=ds.length+1)
    simp only [collectedBatch,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
      Nat.add_zero,List.length_append,List.length_singleton,←Nat.add_assoc]
    exact ((hOld.append_right _).append_right _).trans hStep

end P13.OneHole
