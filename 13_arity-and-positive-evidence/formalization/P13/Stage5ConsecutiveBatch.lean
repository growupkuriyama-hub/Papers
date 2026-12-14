import P13.DiagonalCollect

/-! Latest Appendix C.1, Step 4: collect the replacements in consecutive
start-to-start pieces. A piece with an untouched prefix accounts for the
protected (p) copies. Only the actual observed distances commute. -/
namespace P13.OneHole.Stage5
open P11.FixedTyping

variable {W : Type*} [Monoid W] {L : Set W}

def consecutiveBatch (a w : W) (p u : ℕ) (ds : List ℕ) : W :=
  ds.foldl (fun z d => z*w*a^(d-p)) (a^u)

theorem consecutive_collect_shift (a w : W) {p u d j : ℕ} (hu : p≤u) (hd : p≤d)
    (hP : WordDist L (w*a^p) (a^p*w)) (hD : WordDist L (w*a^d) (a^d*w)) :
    WordDist L (a^u*w^j*w*a^(d-p)) (a^(u+(d-p))*w^(j+1)) := by
  have h1 : WordDist L (a^p*w^(j+1)) (w^(j+1)*a^p) := hP.symm.power_commute (j+1)
  have h2 : WordDist L (w^(j+1)*a^d) (a^d*w^(j+1)) := (hD.symm.power_commute (j+1)).symm
  have he : a^p*a^(d-p)=a^d := by rw [←pow_add,Nat.add_sub_of_le hd]
  have hm : WordDist L (a^p*w^(j+1)*a^(d-p)) (a^d*w^(j+1)) :=
    ((h1.append_right _).trans (by
      rw [mul_assoc,he]
      exact WordDist.refl _)).trans h2
  have hOld : a^u*w^j*w*a^(d-p)=a^(u-p)*(a^p*w^(j+1)*a^(d-p)) := by
    simp only [pow_succ,←mul_assoc,←pow_add,Nat.sub_add_cancel hu]
  have hNew : a^(u-p)*(a^d*w^(j+1))=a^(u+(d-p))*w^(j+1) := by
    have e : u-p+d=u+(d-p) := by omega
    rw [←mul_assoc,←pow_add,e]
  rw [hOld,←hNew]
  exact hm.append_left _

theorem consecutive_collect (a w : W) {p u : ℕ} (hu : p≤u) (ds : List ℕ)
    (hP : WordDist L (w*a^p) (a^p*w))
    (hd : ∀ d∈ds, p≤d ∧ WordDist L (w*a^d) (a^d*w)) :
    WordDist L (consecutiveBatch a w p u ds)
      (a^(u+(ds.map (·-p)).sum)*w^ds.length) := by
  induction ds using List.reverseRecOn with
  | nil =>
    simp only [consecutiveBatch,List.foldl_nil,List.map_nil,List.sum_nil,Nat.add_zero,
      List.length_nil,pow_zero,mul_one]
    exact WordDist.refl _
  | append_singleton ds d ih =>
    have hh := hd d (List.mem_append_right _ List.mem_cons_self)
    have hOld := ih (fun d hd' => hd d (List.mem_append_left _ hd'))
    have hStep := consecutive_collect_shift a w
      (u:=u+(ds.map (·-p)).sum)
      (hu.trans (Nat.le_add_right u _)) hh.1 hP hh.2 (j:=ds.length)
    simp only [consecutiveBatch,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
      Nat.add_zero,List.length_append,List.length_singleton,←Nat.add_assoc]
    exact ((hOld.append_right _).append_right _).trans hStep

theorem consecutive_batch_type {M : Type*} [Monoid M] (s : W→*M)
    (a w : W) (p u : ℕ) (ds : List ℕ) (hPos : 0<ds.length)
    (hLeft : s a*s w=s w) (hRight : s w*s a=s w) :
    s (consecutiveBatch a w p u ds)=(s w)^ds.length := by
  have hR (k : ℕ) : s w*(s a)^k=s w := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,←mul_assoc,ih,hRight]
  have hL (k : ℕ) : (s a)^k*s w=s w := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_assoc,ih,hLeft]
  have hAll (ds : List ℕ) : s (consecutiveBatch a w p u ds)=(s a)^u*(s w)^ds.length := by
    induction ds using List.reverseRecOn with
    | nil => simp [consecutiveBatch]
    | append_singleton ds d ih =>
      simp only [consecutiveBatch,List.foldl_append,List.foldl_cons,List.foldl_nil,
        List.length_append,List.length_singleton,map_mul,map_pow]
      change s (consecutiveBatch a w p u ds)*s w*(s a)^(d-p)=(s a)^u*(s w)^(ds.length+1)
      rw [mul_assoc,hR,ih,mul_assoc,←pow_succ]
  rw [hAll]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
  rw [hm,pow_succ',←mul_assoc,hL]

theorem consecutive_batch_weight (weight : W→ℕ)
    (one : weight 1=0) (add : ∀ x y, weight (x*y)=weight x+weight y)
    (a w : W) (p u : ℕ) (ds : List ℕ) :
    weight (consecutiveBatch a w p u ds)=
      (u+(ds.map (·-p)).sum)*weight a+ds.length*weight w := by
  have powW (x : W) (k : ℕ) : weight (x^k)=k*weight x := by
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ,add,ih,Nat.succ_mul]
  induction ds using List.reverseRecOn with
  | nil => simp [consecutiveBatch,powW]
  | append_singleton ds d ih =>
    have h : consecutiveBatch a w p u (ds++[d])=consecutiveBatch a w p u ds*w*a^(d-p) := by
      simp only [consecutiveBatch,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [h,add,add,ih,powW]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,Nat.add_zero,List.length_append,List.length_singleton,Nat.add_mul]
    omega

theorem consecutive_batch_exact_debit (weight : W→ℕ)
    (one : weight 1=0) (add : ∀ x y, weight (x*y)=weight x+weight y)
    (a w : W) (p u : ℕ) (ds : List ℕ)
    (hMin : ∀ d∈ds, p≤d) (hShort : weight w < p*weight a) (hPos : 0<ds.length) :
    let gain := ds.length*(p*weight a-weight w)
    weight (consecutiveBatch a w p u ds)+gain=(u+ds.sum)*weight a ∧ 0<gain := by
  have hSum : (ds.map (·-p)).sum+ds.length*p=ds.sum := by
    clear hPos
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have hD := hMin d (by simp)
      have hRest := ih (fun d hMem => hMin d (List.mem_cons_of_mem _ hMem))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  refine ⟨?_,Nat.mul_pos hPos (Nat.sub_pos_of_lt hShort)⟩
  rw [consecutive_batch_weight weight one add, Nat.add_assoc, ←Nat.mul_add,
    Nat.add_sub_of_le hShort.le, ←Nat.mul_assoc, ←Nat.add_mul, Nat.add_assoc, hSum]

end P13.OneHole.Stage5
