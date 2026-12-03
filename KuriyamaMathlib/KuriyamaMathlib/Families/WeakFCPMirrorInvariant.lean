import KuriyamaMathlib.Families.WeakFCPFrameShape
import KuriyamaMathlib.CFG.RestrictedWeightBound

/-! One-sided mirror invariants. A subtree entirely to one side of
the unique dollar cannot pump a positive number of a's or b's:
the other side is fixed. This is preparation for extracting
two disjoint loops on the dollar spine, not the extraction itself. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

theorem V_no_percent (w : Word Letter) (hw : w∈V) : percent∉w :=
  V_excludes hw percent (by decide) (by decide) (by decide)

theorem mirror_cut (u z : Word Letter) (hu : u∈V) (hz : z∈V0)
    (h : u++[dollar]++z∈Lprime) : z=(eraseHash u).reverse := by
  have hDollar : dollar∈u++[dollar]++z := by simp
  have hPercent : percent∉u++[dollar]++z := by
    simp [List.mem_append,V_no_percent u hu,V_no_percent z (V0_subset_V hz)]
  change u++[dollar]++z ∈ (((L1 ∪ L2) ∪ L3) ∪ L4) ∪ L5 at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨v,hv,he⟩ := h
    obtain ⟨rfl,hz'⟩ := separator_split dollar u z v (eraseHash v).reverse
      (dollar_free_V u hu) (dollar_free_V v hv) he
    exact hz'
  · obtain ⟨w,hw,y,hy,t,ht,i,j,_,he⟩ := h
    rw [he] at hDollar
    simp [List.mem_append,powWord,dollar_free_V0 w hw,
      dollar_free_V y (hashTail_subset_V hy),dollar_free_V0 t ht] at hDollar
  · obtain ⟨w,hw,y,hy,t,ht,i,j,_,he⟩ := h
    rw [he] at hDollar
    simp [List.mem_append,powWord,dollar_free_V0 w hw,
      dollar_free_V y (hashTail_subset_V hy),dollar_free_V0 t ht] at hDollar
  · obtain ⟨v,hv,t,ht,k,l,he⟩ := h
    exact False.elim (hPercent (by rw [he]; simp))
  · obtain ⟨v,hv,t,ht,i,j,k,l,_,he⟩ := h
    exact False.elim (hPercent (by rw [he]; simp))

def letterWeight (s x : Letter) : Nat := if x=s then 1 else 0

theorem letterWeight_le_one (s x : Letter) : letterWeight s x≤1 := by
  by_cases h : x=s <;> simp [letterWeight,h]

theorem letterWeight_count (s : Letter) (w : Word Letter) :
    wordWeight (letterWeight s) w=w.count s := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x=s
    · subst x
      simp [letterWeight,ih,Nat.add_comm]
    · simp [letterWeight,ih,h]

theorem eraseHash_count (s : Letter) (hs : s≠hash) (w : Word Letter) :
    (eraseHash w).count s=w.count s := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x=hash
    · subst x
      simpa [eraseHash,hs,Ne.symm hs] using ih
    · have he : eraseHash (x::w)=x::eraseHash w := by
        simp [eraseHash,h]
      rw [he]
      by_cases hx : x=s
      · subst x
        simp [ih]
      · simp [hx,ih]

theorem mirror_count (s : Letter) (hs : s≠hash) (u z : Word Letter)
    (hu : u∈V) (hz : z∈V0) (h : u++[dollar]++z∈Lprime) :
    u.count s=z.count s := by
  rw [mirror_cut u z hu hz h,List.count_reverse,eraseHash_count s hs]

theorem left_mirror_weight_bound {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (hL : grammarLanguage R I=Lprime)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (A : N) (p q z w : Word Letter) (hp : p∈V) (hq : q∈V) (hz : z∈V0)
    (reach : ReachingContext R I A p (q++[dollar]++z))
    (hw : w∈LeastClosedLanguage R A) (hV : w∈V)
    (s : Letter) (hs : s≠hash) :
    w.count s≤(max ρ 1)^(Fintype.card N) := by
  have hinv : ∀ x∈LeastClosedLanguage R A, x∈V →
      (p++x++q).count s=z.count s := by
    intro x hx hv
    have hm := reaching_context_sound R I _ (leastClosed_spp R I) reach x hx
    rw [hL] at hm
    exact mirror_count s hs _ z (V_append _ _ (V_append _ _ hp hv) hq) hz
      (by simpa only [List.append_assoc] using hm)
  have hbase := hinv w hw hV
  rw [← letterWeight_count s w]
  apply weight_bound_of_restricted_invariant R A ρ hρ (letterWeight s)
    (letterWeight_le_one s) (fun x => x=Letter.a ∨ x=Letter.b ∨ x=hash)
    (w.count s) _ w hw hV
  intro x hx hVx
  rw [letterWeight_count]
  have h := hinv x hx hVx
  simp only [List.count_append] at h hbase
  omega

/-- Symmetric bound for an occurrence strictly to the right of dollar.
Only yields over V0 are needed, since pumping down preserves that alphabet. -/
theorem right_mirror_weight_bound {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (hL : grammarLanguage R I=Lprime)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (A : N) (u p q w : Word Letter) (hu : u∈V) (hp : p∈V0) (hq : q∈V0)
    (reach : ReachingContext R I A (u++[dollar]++p) q)
    (hw : w∈LeastClosedLanguage R A) (hV : w∈V0)
    (s : Letter) (hs : s≠hash) :
    w.count s≤(max ρ 1)^(Fintype.card N) := by
  have hinv : ∀ x∈LeastClosedLanguage R A, x∈V0 →
      u.count s=(p++x++q).count s := by
    intro x hx hv
    have hm := reaching_context_sound R I _ (leastClosed_spp R I) reach x hx
    rw [hL] at hm
    exact mirror_count s hs u _ hu (V0_append _ _ (V0_append _ _ hp hv) hq)
      (by simpa only [List.append_assoc] using hm)
  have hbase := hinv w hw hV
  rw [← letterWeight_count s w]
  apply weight_bound_of_restricted_invariant R A ρ hρ (letterWeight s)
    (letterWeight_le_one s) (fun x => x=Letter.a ∨ x=Letter.b)
    (w.count s) _ w hw hV
  intro x hx hVx
  rw [letterWeight_count]
  have h := hinv x hx hVx
  simp only [List.count_append] at h hbase
  omega

end KuriyamaMathlib.WeakFCPWitness
