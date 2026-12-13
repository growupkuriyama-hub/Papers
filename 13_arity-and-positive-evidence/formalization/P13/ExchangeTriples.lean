import P13.ImageReturn

/-! The algebraic first stage of Lemma 5.4: selecting two consecutive
intervals of a displayed sequence with exactly the anchor type. -/
namespace P13.OneHole
open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

def displayed (z : Word A) (gs : List (Word A)) : Word A :=
  (gs.map fun g => z*g).prod*z

theorem displayed_type (s : PosWord A →ₙ* S) (z : PosWord A) (gs : List (Word A)) :
    extendTyping s (displayed z.val gs) =
      (ImageReturn.anchor (S:=S) (s z) (gs.map (extendTyping s)) : WithOne S) := by
  rw [displayed,map_mul,extendTyping_pos,ImageReturn.coe_anchor,map_list_prod,List.map_map,List.map_map]
  congr 2
  simp only [Function.comp_def,map_mul,extendTyping_pos]

private theorem ord_pow_idem {M : Type*} [Monoid M] {e : M} (he : e*e=e)
    {n : ℕ} (hn : 0<n) : e^n=e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih (by omega),he]

set_option maxHeartbeats 600000 in
/-- From a display with 2|S|+1 or more sites, select an actual triple
whose two successive intervals are distributionally equivalent to
the corresponding guarded powers. The shared contexts may differ. -/
theorem active_triple [Fintype S] (s : PosWord A →ₙ* S) (L : Set (Word A))
    (hSub : SubOne L s) (a z : PosWord A) (idem : s a*s a=s a)
    (haz : s a*s z=s z) (gaps : List (Word A)) (pos : ℕ → ℕ)
    (hInc : ∀ i j, i<j → j≤gaps.length → pos i<pos j) (hLen : 2*Fintype.card S≤gaps.length)
    (hImg : ∀ j≤gaps.length,
      (ImageReturn.image (extendTyping s (displayed z.val (gaps.take j)))).ncard =
        (ImageReturn.image (s z : WithOne S)).ncard)
    (shared : ∀ j k, j<k → k≤gaps.length → ∃ l r,
      l*displayed z.val ((gaps.take k).drop j)*r∈L ∧
      l*(a.val^(pos k-pos j)*z.val)*r∈L) :
    ∃ i j k, i<j ∧ j<k ∧ k≤gaps.length ∧
      WordDist L (displayed z.val ((gaps.take j).drop i)) (a.val^(pos j-pos i)*z.val) ∧
      WordDist L (displayed z.val ((gaps.take k).drop j)) (a.val^(pos k-pos j)*z.val) := by
  let gs := gaps.map (extendTyping s)
  have hg : gs.length=gaps.length := List.length_map _
  have hI : ∀ j≤gs.length, (ImageReturn.image
      (ImageReturn.anchor (S:=S) (s z) (gs.take j) : WithOne S)).ncard =
        (ImageReturn.image (s z : WithOne S)).ncard := by
    intro j hj
    have hh := hImg j (hg ▸ hj)
    rw [displayed_type,List.map_take] at hh
    exact hh
  obtain ⟨i,j,k,hij,hjk,hk,h1,h2⟩ := ImageReturn.returns_at_constant_image (s z) gs (hg.symm ▸ hLen) hI
  have hk' := hg ▸ hk
  have hi (u v : ℕ) (huv : u<v) (hv : v≤gaps.length)
      (he : ImageReturn.anchor (S:=S) (s z) ((gs.take v).drop u)=s z) :
      WordDist L (displayed z.val ((gaps.take v).drop u)) (a.val^(pos v-pos u)*z.val) := by
    have hD : 0<pos v-pos u := Nat.sub_pos_of_lt (hInc u v huv hv)
    have he' : extendTyping s (displayed z.val ((gaps.take v).drop u))=(s z : WithOne S) := by
      rw [displayed_type,List.map_drop,List.map_take]
      exact congrArg (fun g : S => (g : WithOne S)) he
    have hr : extendTyping s (a.val^(pos v-pos u)*z.val)=(s z : WithOne S) := by
      rw [map_mul,map_pow,extendTyping_pos,extendTyping_pos,ord_pow_idem _ hD,←WithOne.coe_mul,haz]
      exact congrArg (fun x : S => (x : WithOne S)) idem
    exact wordSubst_extendTyping hSub (he'.trans hr.symm) (shared u v huv hv)
  exact ⟨i,j,k,hij,hjk,hk',hi i j hij (hjk.le.trans hk') h1,hi j k hjk hk' h2⟩

end P13.OneHole
