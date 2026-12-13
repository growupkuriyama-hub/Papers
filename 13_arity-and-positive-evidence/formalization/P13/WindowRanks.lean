import P13.CopyChange

/-! The actual window rank is a maximum of attained minima, not
an arbitrary bound or an additional hypothesis on the grammar. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S]
variable {G : BinaryCFG N A} {X : N}

theorem CopyChange.min_rank {p : Parse G X} {base b K B cap : ℕ}
    (s : PosWord A →ₙ* S) (h : Nonempty (CopyChange p base b K B cap)) :
    ∃ w : CopyChange p base b K B cap, ∀ v : CopyChange p base b K B cap,
      w.val.imageRank s≤v.val.imageRank s := by
  classical
  obtain ⟨w⟩ := h
  let P (n : ℕ) := ∃ w : CopyChange p base b K B cap, w.val.imageRank s=n
  have he : ∃ n, P n := ⟨w.val.imageRank s,w,rfl⟩
  obtain ⟨w',hw'⟩ := Nat.find_spec he
  exact ⟨w',fun v => hw' ▸ Nat.find_min' he ⟨v,rfl⟩⟩

theorem aligned_one_copy {p : Parse G X} (a : PosWord A) (s : PosWord A →ₙ* S)
    (pre post : List A) {R K B cap : ℕ}
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hFit : K+B≤R) (hB : 0<B) (hc : a.val.length≤cap) :
    ∃ w : CopyChange p pre.length a.val.length K B cap,
      w.val.imageRank s=(ImageReturn.image (s a : WithOne S)).ncard := by
  let b := a.val.length
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let l := pre.length+K*b
  let r := pre.length+(K+1)*b
  have hlr : l<r := by dsimp only [l,r]; rw [Nat.add_mul,Nat.one_mul]; omega
  have hl : K+1≤K+B := Nat.add_le_add_left hB _
  have hr : r≤pre.length+(K+B)*b := Nat.add_le_add_left (Nat.mul_le_mul_right b hl) _
  have hFull : pre.length+(K+B)*b≤p.yield.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right b hFit) _).trans (Nat.le_add_right _ _)
  let d := ParseChange.unchanged p l r
  have hSpell : d.factor=a.val.toList := by
    have h := unchanged_aligned_power p pre a.val.toList post R K 1 hWord (hl.trans hFit)
    simpa only [powerWord,List.append_nil] using h
  have hLength : d.factor.length≤cap := by rw [hSpell]; exact hc
  have hAlign : (l-pre.length)%b=0 ∧ (r-pre.length)%b=0 := by
    simp only [l,r,Nat.add_sub_cancel_left,Nat.mul_mod_left,and_self]
  let w : CopyChange p pre.length b K B cap :=
    ⟨⟨l,r,le_rfl,hlr,hr,hr.trans hFull,d,hLength⟩,hAlign⟩
  refine ⟨w,?_⟩
  have h : w.val.word=a := Subtype.ext (by change FreeMonoid.ofList d.factor=a.val; rw [hSpell,FreeMonoid.ofList_toList])
  rw [WindowChange.imageRank,h]

theorem max_window_rank [Fintype S] {p : Parse G X} (a : PosWord A) (s : PosWord A →ₙ* S)
    (pre post : List A) {R B cap : ℕ}
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hFit : B≤R) (hB : 0<B) (hc : a.val.length≤cap) :
    ∃ d ∈ possibleImageRanks (s a),
      (∀ k, k+B≤R → ∃ v : CopyChange p pre.length a.val.length k B cap, v.val.imageRank s≤d) ∧
      (∃ k, k+B≤R ∧ ∀ v : CopyChange p pre.length a.val.length k B cap, d≤v.val.imageRank s) := by
  classical
  let kSet := Fin (R-B+1)
  have hK (k : kSet) : k.val+B≤R := by have hk := k.isLt; change k.val<R-B+1 at hk; omega
  have allMin (k : kSet) :
      ∃ v : CopyChange p pre.length a.val.length k.val B cap,
      ∀ t : CopyChange p pre.length a.val.length k.val B cap, v.val.imageRank s≤t.val.imageRank s := by
    obtain ⟨w,_⟩ := aligned_one_copy a s pre post hWord (hK k) hB hc
    exact CopyChange.min_rank s ⟨w⟩
  choose v hv using allMin
  let rank (k : kSet) := (v k).val.imageRank s
  let k0 : kSet := ⟨0,by omega⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ rank ⟨k0,Finset.mem_univ _⟩
  have hi : rank k≤(ImageReturn.image (s a : WithOne S)).ncard := by
    obtain ⟨w,hw⟩ := aligned_one_copy a s pre post hWord (hK k) hB hc
    exact (hv k w).trans_eq hw
  refine ⟨rank k,imageRank_mem (s a) (s (v k).val.word) hi,?_,⟨k.val,hK k,hv k⟩⟩
  intro u hu
  let u' : kSet := ⟨u,by omega⟩
  exact ⟨v u',hk u' (Finset.mem_univ _)⟩

def levelGamma (b r : ℕ) : ℕ → ℕ
  | 0 => b
  | t+1 => nextGamma b r (levelGamma b r t)

theorem levelGamma_mono {b r : ℕ} (h : 0<r) : Monotone (levelGamma b r) := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [levelGamma,nextGamma]
  have hh := Nat.mul_le_mul_right (levelGamma b r t+4*b+3) h
  rw [Nat.one_mul] at hh
  omega

end P13.OneHole
