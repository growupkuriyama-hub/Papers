import KuriyamaMathlib.Families.WeakFCPMirrorSpine
import KuriyamaMathlib.CFG.SpineBoundary

/-! Bound both a and b contributions on the *same* actual dollar
spine. This permits successive pure-block extraction under one
weight, without replacing the derivation between the two pumps. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

def mirrorABWeight (x : Letter) : Nat := letterWeight a x + letterWeight b x

theorem mirrorABWeight_a : mirrorABWeight a = 1 := by decide
theorem mirrorABWeight_b : mirrorABWeight b = 1 := by decide

theorem mirrorABWeight_count (w : Word Letter) :
    wordWeight mirrorABWeight w = w.count a + w.count b := by
  have hh : wordWeight mirrorABWeight w =
      wordWeight (letterWeight a) w + wordWeight (letterWeight b) w := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      simp only [wordWeight_cons, mirrorABWeight, ih]
      omega
  rw [hh, letterWeight_count, letterWeight_count]

theorem mirror_rule_prefix_bound_ab {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (hL : grammarLanguage R I=Lprime)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (A : N) (p q l u v : Word Letter)
    (hp : p∈V) (hl : l∈V) (hu : u∈V) (hv : v∈V0) (hq : q∈V0)
    (reach : ReachingContext R I A p q)
    (pre rest : List (MixedSymbol N Letter))
    (hr : R A (pre++rest))
    (hpre : RhsRealizes (LeastClosedLanguage R) pre l)
    (hrest : RhsRealizes (LeastClosedLanguage R) rest (u++[dollar]++v)) :
    wordWeight mirrorABWeight l≤2*(ρ*(max ρ 1)^(Fintype.card N)) := by
  have ha := mirror_rule_prefix_bound R I hL ρ hρ a (by decide)
    A p q l u v hp hl hu hv hq reach pre rest hr hpre hrest
  have hb := mirror_rule_prefix_bound R I hL ρ hρ b (by decide)
    A p q l u v hp hl hu hv hq reach pre rest hr hpre hrest
  rw [letterWeight_count] at ha hb
  rw [mirrorABWeight_count]
  omega

theorem mirror_spine_bounded_ab {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (hL : grammarLanguage R I=Lprime)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    {A : N} {x y : Word Letter}
    (spine : MarkerSpine R dollar A x y) :
    ∀ p q : Word Letter, p∈V → q∈V0 → x∈V → y∈V0 →
      ReachingContext R I A p q →
      BoundedMarkerSpine R dollar mirrorABWeight
        (2*(ρ*(max ρ 1)^(Fintype.card N))) A x y := by
  induction spine with
  | stop A pre post l r hr hl hy =>
    intro p q hp hq hV hV0 reach
    have hrest : RhsRealizes (LeastClosedLanguage R) (Sum.inr dollar::post)
        ([]++[dollar]++r) := ⟨r,rfl,hy⟩
    exact BoundedMarkerSpine.stop A pre post l r hr hl hy
      (mirror_rule_prefix_bound_ab R I hL ρ hρ A p q l [] r
        hp hV (by simp [V]) hV0 hq reach pre (Sum.inr dollar::post) hr hl hrest)
  | step A B pre post l r x y hr hl hy inner ih =>
    intro p q hp hq hV hV0 reach
    obtain ⟨hlV,hxV⟩ := V_parts hV
    obtain ⟨hyV,hrV⟩ := V0_parts hV0
    have hrest : RhsRealizes (LeastClosedLanguage R) (Sum.inl B::post)
        (x++[dollar]++(y++r)) := by
      have hh : RhsRealizes (LeastClosedLanguage R) (Sum.inl B::post)
          ((x++[dollar]++y)++r) :=
        ⟨x++[dollar]++y,r,rfl,inner.yield,hy⟩
      simpa only [List.append_assoc] using hh
    have hb := mirror_rule_prefix_bound_ab R I hL ρ hρ A p q l x (y++r)
      hp hlV hxV hV0 hq reach pre (Sum.inl B::post) hr hl hrest
    have hreach := ReachingContext.child A B p q l r pre post reach hr hl hy
    exact BoundedMarkerSpine.step A B pre post l r x y hr hl hy hb
      (ih (p++l) (r++q) (V_append _ _ hp hlV) (V0_append _ _ hrV hq) hxV hyV hreach)

/-- Every actual mirror word has an initial spine with a simultaneous
a/b weight cap. The two-block extraction theorem can now be applied
with s=a and t=b. -/
theorem mirror_word_ab_spine {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (hL : grammarLanguage R I=Lprime)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (u z : Word Letter) (hu : u∈V) (hz : z∈V0)
    (hw : u++[dollar]++z∈Lprime) :
    ∃ A∈I, BoundedMarkerSpine R dollar mirrorABWeight
      (2*(ρ*(max ρ 1)^(Fintype.card N))) A u z := by
  have hw' : u++[dollar]++z∈grammarLanguage R I := hL.symm ▸ hw
  obtain ⟨A,hA,ha⟩ := hw'
  obtain ⟨x,y,he,spine⟩ := yield_marker_spine R A _ ha dollar (by simp)
  have hcounts := congrArg (fun w : Word Letter => w.count dollar) he
  have hU : u.count dollar=0 := List.count_eq_zero.mpr (dollar_free_V u hu)
  have hZ : z.count dollar=0 := List.count_eq_zero.mpr (dollar_free_V0 z hz)
  simp [List.count_append,hU,hZ] at hcounts
  have hx : dollar∉x := List.count_eq_zero.mp (by omega)
  obtain ⟨rfl,rfl⟩ := separator_split dollar u z x y (dollar_free_V u hu) hx he
  exact ⟨A,hA,mirror_spine_bounded_ab R I hL ρ hρ spine [] []
    (by simp [V]) (by simp [V0]) hu hz (ReachingContext.root A hA)⟩

end KuriyamaMathlib.WeakFCPWitness
