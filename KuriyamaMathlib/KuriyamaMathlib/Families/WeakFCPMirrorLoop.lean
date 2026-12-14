import KuriyamaMathlib.Families.WeakFCPMirrorInvariant
import KuriyamaMathlib.CFG.PurePrefixSpine

/-! Match the other half of a pure-letter loop using the mirror
count invariant. The proof uses actual zero and one iterations,
not an assumption about how the right derivation tree is shaped. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter

theorem mirror_loop_count (p l x y r q : Word Letter)
    (hp : p∈V) (hl : l∈V) (hx : x∈V)
    (hy : y∈V0) (hr : r∈V0) (hq : q∈V0)
    (h0 : (p++x)++[dollar]++(y++q)∈Lprime)
    (h1 : (p++l++x)++[dollar]++(y++r++q)∈Lprime)
    (s : Letter) (hs : s≠hash) :
    l.count s=r.count s := by
  have hzero := mirror_count s hs _ _
    (V_append _ _ hp hx) (V0_append _ _ hy hq) h0
  have hone := mirror_count s hs _ _
    (V_append _ _ (V_append _ _ hp hl) hx)
    (V0_append _ _ (V0_append _ _ hy hr) hq) h1
  simp only [List.count_append] at hzero hone
  omega

theorem pureWord_eq_replicate {α : Type*} (s : α) (w : Word α)
    (hw : PureWord s w) : w=List.replicate w.length s := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have he := hw x (by simp)
    subst x
    have hh := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons s) hh

theorem mirror_loop_matching (p l x y r q : Word Letter)
    (hp : p∈V) (hl : l∈V) (hx : x∈V)
    (hy : y∈V0) (hr : r∈V0) (hq : q∈V0)
    (h0 : (p++x)++[dollar]++(y++q)∈Lprime)
    (h1 : (p++l++x)++[dollar]++(y++r++q)∈Lprime)
    (s : Letter) (hs : s=a ∨ s=b) (hpure : PureWord s l) :
    r=l := by
  have hA := mirror_loop_count p l x y r q hp hl hx hy hr hq h0 h1 a (by decide)
  have hB := mirror_loop_count p l x y r q hp hl hx hy hr hq h0 h1 b (by decide)
  have hcount := mirror_loop_count p l x y r q hp hl hx hy hr hq h0 h1 s
    (by rcases hs with rfl | rfl <;> decide)
  have hrpure : PureWord s r := by
    intro t ht
    rcases hr t ht with h | h
    · subst t
      rcases hs with rfl | rfl
      · rfl
      · have hnot : a∉l := by
          intro hm
          have he := hpure a hm
          cases he
        have hn := List.count_eq_zero.mpr hnot
        have hrzero : r.count a=0 := by omega
        exact False.elim ((List.count_eq_zero.mp hrzero) ht)
    · subst t
      rcases hs with rfl | rfl
      · have hnot : b∉l := by
          intro hm
          have he := hpure b hm
          cases he
        have hn := List.count_eq_zero.mpr hnot
        have hrzero : r.count b=0 := by omega
        exact False.elim ((List.count_eq_zero.mp hrzero) ht)
      · rfl
  have hL := pureWord_eq_replicate s l hpure
  have hR := pureWord_eq_replicate s r hrpure
  have hlen : l.length=r.length := by
    calc
      l.length = l.count s := by
        rw [← letterWeight_count]
        exact (pureWord_weight (letterWeight s) s (by simp [letterWeight]) l hpure).symm
      _ = r.count s := hcount
      _ = r.length := by
        rw [← letterWeight_count]
        exact pureWord_weight (letterWeight s) s (by simp [letterWeight]) r hrpure
  rw [hR,hL,hlen]

end KuriyamaMathlib.WeakFCPWitness
