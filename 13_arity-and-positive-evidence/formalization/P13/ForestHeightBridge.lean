import P13.ShortWidthForestCut
import P13.WindowRank

/-! The sharpened Lemma 5.7 uses the forest theorem on the actual
semigroup T × T, not on its fresh-identity enlargement. Positivity
of both sides of every cut, including shortened blocks, is checked
before importing the numerical height hypothesis. -/
namespace P13.OneHole.ForestCut

open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation
variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

def OrderedTree {V : Type*} [Semigroup V] (value : ℕ→ℕ→V) : ℕ→ℕ→ℕ→Prop
  | 0,i,j => j=i+1
  | h+1,i,j => j=i+1 ∨ ∃ (r : ℕ) (c : Fin (r+1)→ℕ), 2≤r ∧ c 0=i ∧ c (Fin.last r)=j ∧
      (∀ k : Fin r,c k.castSucc<c k.succ ∧ OrderedTree value h (c k.castSucc) (c k.succ)) ∧
      (3≤r → ∃ a : V,a*a=a ∧ ∀ k : Fin r,value (c k.castSucc) (c k.succ)=a)

def RamseyanHeight (V : Type*) [Semigroup V] [Fintype V] : Prop :=
  ∀ (n : ℕ) (v : ℕ→ℕ→V), 0<n →
    (∀ i j k, i<j → j<k → k≤n → v i k=v i j*v j k) →
    OrderedTree v (3*Fintype.card V) 0 n

private def liftPair : (T×T) →ₙ* PairValue T where
  toFun a := ((a.1 : WithOne T),(a.2 : WithOne T))
  map_mul' _ _ := Prod.ext (WithOne.coe_mul _ _) (WithOne.coe_mul _ _)

omit [Fintype T] in
private theorem liftPair_inj : Function.Injective (liftPair (T:=T)) := by
  intro a b h
  exact Prod.ext (WithOne.coe_inj.mp (congrArg Prod.fst h))
    (WithOne.coe_inj.mp (congrArg Prod.snd h))

omit [Fintype T] in
theorem lift_tree {n : ℕ} {v : ℕ→ℕ→T×T} {w : ℕ→ℕ→PairValue T}
    (hPoint : ∀ i j, i<j → j≤n → liftPair (v i j)=w i j)
    {height i j : ℕ} (hb : j≤n) (tree : OrderedTree v height i j) :
    GoodTree w height i j := by
  induction height generalizing i j with
  | zero => exact tree
  | succ height ih =>
    change j=i+1 ∨ ∃ _ _, _ at tree ⊢
    rcases tree with hs|⟨r,c,hr,hc0,hcR,hChild,hIdem⟩
    · exact .inl hs
    · have hm : StrictMono c := Fin.strictMono_iff_lt_succ.mpr (fun k => (hChild k).1)
      have hf (k : Fin r) : c k.succ≤n :=
        (hm.monotone (Fin.le_last _)).trans (hcR ▸ hb)
      refine .inr ⟨r,c,hr,hc0,hcR,fun k => ⟨(hChild k).1,ih (hf k) (hChild k).2⟩,?_⟩
      intro h
      obtain ⟨a,ha,hh⟩ := hIdem h
      refine ⟨liftPair a,by rw [←map_mul,ha],fun k => ?_⟩
      rw [←hPoint _ _ (hChild k).1 (hf k),hh k]

variable {n : ℕ} (u : ShorteningTape p n) (t : PosWord A→ₙ* T)

omit [Fintype T] in
/-- Every positive cut has values in T in both coordinates, even after
all literal replacements. No identity outside T enters the forest. -/
theorem positive_cut_value {i j : ℕ} (h : i<j) (hj : j≤n) :
    ∃ a : T×T, liftPair a=u.walk t i (j-i) := by
  obtain ⟨b,hb⟩ := u.block_for_interval t h hj
  refine ⟨(t (b.old.positiveFactor b.pos b.fit),t (b.edit.positiveFactor b.pos b.fit)),?_⟩
  rw [←hb]
  apply Prod.ext
  · change (t (b.old.positiveFactor b.pos b.fit) : WithOne T)=
      extendTyping t (b.old.positiveFactor b.pos b.fit).val
    exact (extendTyping_pos t _).symm
  · change (t (b.edit.positiveFactor b.pos b.fit) : WithOne T)=
      extendTyping t (b.edit.positiveFactor b.pos b.fit).val
    exact (extendTyping_pos t _).symm

theorem from_RamseyanHeight (hn : 0<n) (H : RamseyanHeight (T×T)) :
    GoodTree (fun i j => u.walk t i (j-i)) (3*(Fintype.card T)^2) 0 n := by
  classical
  let v (i j : ℕ) := if h : i<j ∧ j≤n then
      Classical.choose (positive_cut_value u t h.1 h.2)
    else Classical.choose (positive_cut_value u t (i:=0) (j:=1) (by omega) (by omega))
  have hv (i j : ℕ) (hi : i<j) (hj : j≤n) : liftPair (v i j)=u.walk t i (j-i) := by
    simp only [v,dif_pos (And.intro hi hj)]
    exact Classical.choose_spec (positive_cut_value u t hi hj)
  have hMul (i j k : ℕ) (hi : i<j) (hj : j<k) (hk : k≤n) : v i k=v i j*v j k := by
    apply liftPair_inj
    rw [map_mul,hv i k (hi.trans hj) hk,hv i j hi (hj.le.trans hk),hv j k hj hk]
    exact u.walk_splits t hi.le hj.le
  have h := lift_tree hv le_rfl (H n v hn hMul)
  simpa only [Fintype.card_prod,pow_two] using h

/-- Exact printed cutoff with only the standard semigroup forest
height as external input. The positive row uses precisely |T|² colours. -/
theorem safe_width_from_RamseyanHeight (t : PosWord A→ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p))
    (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T))
    (H : RamseyanHeight (T×T)) :
    ds.length≤(2*(Fintype.card T).factorial)^(3*(Fintype.card T)^2) := by
  by_cases h : 0<ds.length
  · exact safe_width_of_forest_height t C P hP hFit hOld hMinimal ds hOrder hSpan hSafe
      (fun u => from_RamseyanHeight u t h H)
  · omega

end P13.OneHole.ForestCut
