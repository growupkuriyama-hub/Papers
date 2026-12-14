import KuriyamaMathlib.Families.WeakFCPMirrorInvariant
import KuriyamaMathlib.CFG.BoundedMarkerSpine
import KuriyamaMathlib.CFG.RestrictedRhsWeight

/-! Establish the per-edge cap on an actual dollar spine of a
mirror word. The cap follows from the count invariant under replacing
a left sibling forest, and the grammar's finite RHS budget. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

theorem V_parts {u v : Word Letter} (h : u++v∈V) : u∈V ∧ v∈V :=
  ⟨fun x hx => h x (List.mem_append.mpr (Or.inl hx)),
    fun x hx => h x (List.mem_append.mpr (Or.inr hx))⟩

theorem V0_parts {u v : Word Letter} (h : u++v∈V0) : u∈V0 ∧ v∈V0 :=
  ⟨fun x hx => h x (List.mem_append.mpr (Or.inl hx)),
    fun x hx => h x (List.mem_append.mpr (Or.inr hx))⟩

theorem mirror_rule_prefix_bound {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (hL : grammarLanguage R I=Lprime)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (s : Letter) (hs : s≠hash)
    (A : N) (p q l u v : Word Letter)
    (hp : p∈V) (hl : l∈V) (hu : u∈V) (hv : v∈V0) (hq : q∈V0)
    (reach : ReachingContext R I A p q)
    (pre rest : List (MixedSymbol N Letter))
    (hr : R A (pre++rest))
    (hpre : RhsRealizes (LeastClosedLanguage R) pre l)
    (hrest : RhsRealizes (LeastClosedLanguage R) rest (u++[dollar]++v)) :
    wordWeight (letterWeight s) l≤ρ*(max ρ 1)^(Fintype.card N) := by
  have hinv : ∀ w, RhsRealizes (LeastClosedLanguage R) pre w → w∈V →
      (p++w++u).count s=(v++q).count s := by
    intro w hw hwV
    have hy : w++(u++[dollar]++v)∈LeastClosedLanguage R A :=
      leastClosed_closed R A ⟨pre++rest,hr,
        rhs_realizes_append _ pre rest w _ hw hrest⟩
    have hh := reaching_context_sound R I _ (leastClosed_spp R I) reach _ hy
    rw [hL] at hh
    exact mirror_count s hs _ _ (V_append _ _ (V_append _ _ hp hwV) hu)
      (V0_append _ _ hv hq) (by simpa only [List.append_assoc] using hh)
  have hbase := hinv l hpre hl
  have h := rhs_weight_bound_of_restricted_invariant R ρ hρ
    (letterWeight s) (letterWeight_le_one s)
    (fun x => x=Letter.a ∨ x=Letter.b ∨ x=hash) pre l hpre hl
    (by
      intro w hw hwV
      have hh := hinv w hw hwV
      rw [letterWeight_count,letterWeight_count]
      simp only [List.count_append] at hh hbase
      omega)
  have hpLen : pre.length≤ρ := by
    have hh := hρ A (pre++rest) hr
    simp only [List.length_append] at hh
    omega
  exact h.trans (Nat.mul_le_mul_right _ hpLen)

theorem mirror_spine_bounded {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (hL : grammarLanguage R I=Lprime)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (s : Letter) (hs : s≠hash)
    {A : N} {x y : Word Letter}
    (spine : MarkerSpine R dollar A x y) :
    ∀ p q : Word Letter, p∈V → q∈V0 → x∈V → y∈V0 →
      ReachingContext R I A p q →
      BoundedMarkerSpine R dollar (letterWeight s)
        (ρ*(max ρ 1)^(Fintype.card N)) A x y := by
  induction spine with
  | stop A pre post l r hr hl hy =>
    intro p q hp hq hV hV0 reach
    have hrest : RhsRealizes (LeastClosedLanguage R) (Sum.inr dollar::post)
        ([]++[dollar]++r) := ⟨r,rfl,hy⟩
    exact BoundedMarkerSpine.stop A pre post l r hr hl hy
      (mirror_rule_prefix_bound R I hL ρ hρ s hs A p q l [] r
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
    have hb := mirror_rule_prefix_bound R I hL ρ hρ s hs A p q l x (y++r)
      hp hlV hxV hV0 hq reach pre (Sum.inl B::post) hr hl hrest
    have hreach := ReachingContext.child A B p q l r pre post reach hr hl hy
    exact BoundedMarkerSpine.step A B pre post l r x y hr hl hy hb
      (ih (p++l) (r++q) (V_append _ _ hp hlV) (V0_append _ _ hrV hq) hxV hyV hreach)

/-- A long left block in a genuine mirror word gives an actual
positive-weight dollar-spine loop. This does not yet guarantee
that the loop is contained in a chosen pure-letter block. -/
theorem mirror_word_left_pump {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (hL : grammarLanguage R I=Lprime)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (s : Letter) (hs : s≠hash) (u z : Word Letter)
    (hu : u∈V) (hz : z∈V0)
    (hw : u++[dollar]++z∈Lprime)
    (hlarge : (Fintype.card N+1)*(ρ*(max ρ 1)^(Fintype.card N))<u.count s) :
    LeftSpinePump R I dollar (letterWeight s)
      (ρ*(max ρ 1)^(Fintype.card N)) u z := by
  have hw' : u++[dollar]++z∈grammarLanguage R I := hL.symm ▸ hw
  obtain ⟨A,hA,ha⟩ := hw'
  obtain ⟨x,y,he,spine⟩ :=
    yield_marker_spine R A _ ha dollar (by simp)
  have hcounts := congrArg (fun w : Word Letter => w.count dollar) he
  have hU : u.count dollar=0 := List.count_eq_zero.mpr (dollar_free_V u hu)
  have hZ : z.count dollar=0 := List.count_eq_zero.mpr (dollar_free_V0 z hz)
  simp [List.count_append,hU,hZ] at hcounts
  have hx : dollar∉x := List.count_eq_zero.mp (by omega)
  obtain ⟨rfl,rfl⟩ := separator_split dollar u z x y (dollar_free_V u hu) hx he
  have hb := mirror_spine_bounded R I hL ρ hρ s hs spine [] []
    (by simp [V]) (by simp [V0]) hu hz (ReachingContext.root A hA)
  apply bounded_marker_spine_pump R I dollar (letterWeight s) _ A u z hA hb
  rw [letterWeight_count]
  exact hlarge

end KuriyamaMathlib.WeakFCPWitness
