import KuriyamaMathlib.Families.WeakFCPNestedMirror

/-! The two independently iterable mirror loops yield genuine
reaching contexts with opposite first-block count imbalances.
The right suffix is nonempty in both contexts (both loops are
iterated at least once), ruling out percent-tail completions
after a suitable substitution argument. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

theorem pump_left_append (l x y : Word Letter) (n : Nat) :
    pumpWord l [] (x++y) n = pumpWord l [] x n ++ y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pumpWord,List.append_nil,ih,List.append_assoc]

theorem pump_V0 (l r x : Word Letter)
    (hl : l∈V0) (hr : r∈V0) (hx : x∈V0) (n : Nat) :
    pumpWord l r x n ∈ V0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact V0_append _ _ (V0_append _ _ hl ih) hr

theorem pump_count_left (l x : Word Letter) (s : Letter) (n : Nat) :
    (pumpWord l [] x n).count s = n * l.count s + x.count s := by
  induction n with
  | zero => simp [pumpWord]
  | succ n ih =>
    simp only [pumpWord,List.append_nil,List.count_append,ih,Nat.succ_mul]
    omega

theorem pump_right_length (r x : Word Letter) (n : Nat) :
    (pumpWord [] r x n).length = n*r.length + x.length := by
  induction n with
  | zero => simp [pumpWord]
  | succ n ih =>
    simp only [pumpWord,List.nil_append,List.length_append,ih,Nat.succ_mul]
    omega

theorem pure_count_self (s : Letter) (w : Word Letter) (h : PureWord s w) :
    w.count s = w.length := by
  have he := spine_pure_eq_replicate s w h
  calc
    w.count s = (List.replicate w.length s).count s := congrArg (fun z => z.count s) he
    _ = w.length := by simp

theorem pure_count_other (s t : Letter) (h : t≠s) (w : Word Letter)
    (hw : PureWord s w) : w.count t=0 := by
  apply List.count_eq_zero.mpr
  intro ht
  exact h (hw t ht)

theorem pure_V0 (s : Letter) (hs : s=a ∨ s=b)
    (w : Word Letter) (hw : PureWord s w) : w∈V0 := by
  intro t ht
  rw [hw t ht]
  exact hs

/-- The witness retains the dollar yield and two contexts whose
first hash-delimited blocks impose opposite inequalities. -/
def KYImbalanceWitness {N : Type*} (R : MixedRules N Letter) (I : Set N) : Prop :=
  ∃ (D : N) (x y : Word Letter),
    x∈V ∧ y∈V0 ∧ x++[dollar]++y∈LeastClosedLanguage R D ∧
    (∃ (w z : Word Letter) (m : Nat),
      w∈V0 ∧ z∈V0 ∧ z≠[] ∧ w.count b < w.count a ∧
      ReachingContext R I D (w++[hash]++powWord a m) z) ∧
    (∃ (w z : Word Letter) (m : Nat),
      w∈V0 ∧ z∈V0 ∧ z≠[] ∧ w.count a < w.count b ∧
      ReachingContext R I D (w++[hash]++powWord a m) z)

theorem ky_imbalance_of_loops {N : Type*} (R : MixedRules N Letter)
    (I : Set N) (H : KYLoopWitness R I) : KYImbalanceWitness R I := by
  obtain ⟨A,B,D,p,q,l,r,s,t,u,v,g,h,x,y,ho,hl,hm,hu,hinner,
    hp,hlpure,hlne,hr,⟨sa,sb,hs⟩,hupure,hune,hv,
    ⟨gb,ga,hg⟩,hq,ht,hh,hx,hy,hyield⟩ := H
  subst r
  subst v
  have hp0 := pure_V0 a (Or.inl rfl) p hp
  have hl0 := pure_V0 a (Or.inl rfl) l hlpure
  have hu0 := pure_V0 b (Or.inr rfl) u hupure
  have hs0 : s∈V0 := by
    rw [hs]
    exact V0_append _ _ (powWord_V0 a (Or.inl rfl) sa) (powWord_V0 b (Or.inr rfl) sb)
  have hgb := powWord_V0 b (Or.inr rfl) gb
  have hnil : ([] : Word Letter)∈V0 := by simp [V0]
  let W := fun i j : Nat => p++pumpWord l [] s i++pumpWord u [] (powWord b gb) j
  let Z := fun i j : Nat => pumpWord [] u h j++pumpWord [] l t i++q
  have hreach : ∀ i j, ReachingContext R I D (W i j++[hash]++powWord a ga) (Z i j) := by
    intro i j
    have H := nested_loops_reach R I ho hl hm hu hinner i j
    rw [hg,pump_left_append u (powWord b gb) ([hash]++powWord a ga) j] at H
    simpa only [W,Z,List.append_assoc] using H
  have hW : ∀ i j, W i j∈V0 := by
    intro i j
    exact V0_append _ _ (V0_append _ _ hp0 (pump_V0 l [] s hl0 hnil hs0 i))
      (pump_V0 u [] _ hu0 hnil hgb j)
  have hZ : ∀ i j, Z i j∈V0 := by
    intro i j
    exact V0_append _ _ (V0_append _ _ (pump_V0 [] u h hnil hu0 hh j)
      (pump_V0 [] l t hnil hl0 ht i)) hq
  have hlpos : 0<l.length := by
    by_contra hn
    exact hlne (List.length_eq_zero_iff.mp (by omega))
  have hupos : 0<u.length := by
    by_contra hn
    exact hune (List.length_eq_zero_iff.mp (by omega))
  have hZne : ∀ i j, 0<i → Z i j≠[] := by
    intro i j hi he
    have hlen := congrArg List.length he
    simp only [Z,List.length_append,pump_right_length,List.length_nil] at hlen
    have hp : i*1 ≤ i*l.length := Nat.mul_le_mul_left i (by omega)
    omega
  have hA : ∀ i j, (W i j).count a = p.count a + i*l.length+s.count a := by
    intro i j
    simp only [W,List.count_append,pump_count_left,pure_count_self a l hlpure,
      pure_count_other b a (by decide) u hupure,pow_count_other a b (by decide) gb,
      Nat.mul_zero,Nat.add_zero]
    omega
  have hB : ∀ i j, (W i j).count b = s.count b + j*u.length+gb := by
    intro i j
    simp only [W,List.count_append,pump_count_left,pure_count_other a b (by decide) p hp,
      pure_count_other a b (by decide) l hlpure,pure_count_self b u hupure,
      pow_count_same b gb,Nat.mul_zero,Nat.zero_add]
  let i := s.count b + u.length + gb + 1
  let j := p.count a + l.length + s.count a + 1
  have hi : 0<i := by dsimp [i]; omega
  have hj : 0<j := by dsimp [j]; omega
  have hia : (W i 1).count b < (W i 1).count a := by
    rw [hA,hB,Nat.one_mul]
    have hmul : i*1 ≤ i*l.length := Nat.mul_le_mul_left i (by omega)
    simp only [Nat.mul_one] at hmul
    dsimp [i] at hmul ⊢
    omega
  have hjb : (W 1 j).count a < (W 1 j).count b := by
    rw [hA,hB,Nat.one_mul]
    have hmul : j*1 ≤ j*u.length := Nat.mul_le_mul_left j (by omega)
    simp only [Nat.mul_one] at hmul
    dsimp [j] at hmul ⊢
    omega
  exact ⟨D,x,y,hx,hy,hyield,
    ⟨W i 1,Z i 1,ga,hW i 1,hZ i 1,hZne i 1 hi,hia,hreach i 1⟩,
    ⟨W 1 j,Z 1 j,ga,hW 1 j,hZ 1 j,hZne 1 j (by decide),hjb,hreach 1 j⟩⟩

end KuriyamaMathlib.WeakFCPWitness
