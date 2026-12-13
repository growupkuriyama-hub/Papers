import P11.CFGSentinelPositions
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic

/-! The minimum distance and gcd of all left-to-right sentinel
pairs. The finite enumeration retains ordered *occurrences*, not just
distinct words or a set of nonterminal labels. -/

namespace P11.FixedTyping.BinaryCFG

variable {B C : Type*}

def orderedPairs : List B → List (B × B)
  | [] => []
  | x::xs => xs.map (fun y => (x,y)) ++ orderedPairs xs

theorem mem_orderedPairs {xs : List B} {x y : B} :
    (x,y) ∈ orderedPairs xs ↔ ∃ pre mid post, xs=pre++[x]++mid++[y]++post := by
  induction xs with
  | nil =>
    constructor
    · simp [orderedPairs]
    · rintro ⟨pre,mid,post,h⟩
      cases pre <;> simp at h
  | cons a as ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with hm | hp
      · obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
        cases he
        obtain ⟨mid,post,rfl⟩ := List.append_of_mem hb
        exact ⟨[],mid,post,by simp [List.append_assoc]⟩
      · obtain ⟨pre,mid,post,hh⟩ := ih.mp hp
        exact ⟨a::pre,mid,post,by simp only [List.cons_append,← hh]⟩
    · rintro ⟨pre,mid,post,hh⟩
      cases pre with
      | nil =>
        simp only [List.nil_append,List.singleton_append,List.cons_append,List.cons.injEq] at hh
        obtain ⟨rfl,rfl⟩ := hh
        exact List.mem_append_left _ (List.mem_map.mpr ⟨y,by simp,rfl⟩)
      | cons b bs =>
        simp only [List.cons_append,List.cons.injEq] at hh
        exact List.mem_append_right _ (ih.mpr ⟨bs,mid,post,hh.2⟩)

theorem orderedPairs_map (f : B → C) (xs : List B) :
    orderedPairs (xs.map f) = (orderedPairs xs).map (fun (x,y) => (f x,f y)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,orderedPairs,List.map_append,List.map_map,Function.comp_def,ih]

def distances (xs : List ℕ) : List ℕ := (orderedPairs xs).map (fun (x,y) => y-x)

theorem pair_gap_mem {l : List ℕ} {x y : ℕ} (hp : (x,y) ∈ orderedPairs l) :
    y-x ∈ distances l := List.mem_map.mpr ⟨(x,y),hp,rfl⟩

theorem orderedPairs_rel {l : List B} {r : B → B → Prop} (h : l.Pairwise r)
    {x y : B} (hp : (x,y) ∈ orderedPairs l) : r x y := by
  induction l with
  | nil => cases hp
  | cons z zs ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    rcases List.mem_append.mp hp with hw | hw
    · obtain ⟨w,hw,h⟩ := List.mem_map.mp hw
      cases h
      exact h₁ _ hw
    · exact ih h₂ hw

theorem distances_pos {l : List ℕ} (hs : l.Pairwise (· < ·)) :
    ∀ d ∈ distances l, 0 < d := by
  intro d hd
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp hd
  exact Nat.sub_pos_of_lt (orderedPairs_rel hs hp)

theorem distances_nonempty {l : List ℕ} (h : 2 ≤ l.length) :
    ∃ d, d ∈ distances l := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      refine ⟨b-a,pair_gap_mem (x := a) (y := b) ?_⟩
      exact mem_orderedPairs.mpr ⟨[],[],l,rfl⟩

/-- If every interval between two consecutive starts has width at
least d₀, there are at most (n-1)/d₀ such intervals. Work with the
multiplicative statement so degree and strictness are explicit. -/
theorem diameter_lower {l : List ℕ} {n d₀ : ℕ} (hn : 0 < n)
    (hs : l.Pairwise (· < ·)) (hbound : ∀ x ∈ l, x<n)
    (hm : ∀ d ∈ distances l, d₀≤d) : (l.length-1)*d₀ < n := by
  have aux : ∀ (x : ℕ) (xs : List ℕ),
      (x::xs).Pairwise (· < ·) → (∀ y ∈ x::xs, y<n) →
      (∀ d ∈ distances (x::xs), d₀≤d) → x+xs.length*d₀<n := by
    intro x xs
    induction xs generalizing x with
    | nil => intro _ h _; simpa using h x (by simp)
    | cons y ys ih =>
      intro hp hh hg
      have hxy := (List.pairwise_cons.mp hp).1 y (by simp)
      have h₁ : d₀≤y-x := hg _ (pair_gap_mem (mem_orderedPairs.mpr ⟨[],[],ys,rfl⟩))
      have h₂ := ih y (List.pairwise_cons.mp hp).2
        (fun z hz => hh z (List.mem_cons_of_mem _ hz)) (fun d hd => by
          obtain ⟨⟨u,v⟩,huv,rfl⟩ := List.mem_map.mp hd
          exact hg _ (pair_gap_mem (List.mem_append_right _ huv)))
      rw [List.length_cons,Nat.succ_mul]
      omega
  cases l with
  | nil => simpa using hn
  | cons x xs => have h := aux x xs hs hbound hm; simp only [List.length_cons,Nat.add_sub_cancel]; omega

theorem minimum_dense_bound {n m P d₀ : ℕ} (hm : 2 ≤ m)
    (hspan : (m-1)*d₀ < n) (hdense : n≤m*P) : d₀<2*P := by
  by_contra! h
  have h₁ := Nat.mul_le_mul_left (m-1) h
  have h₂ := Nat.mul_le_mul_right P (show m ≤ (m-1)*2 by omega)
  rw [Nat.mul_assoc] at h₂
  omega

theorem exists_minimum_distance {l : List ℕ} (hs : l.Pairwise (· < ·)) (hc : 2 ≤ l.length) :
    ∃ d₀, d₀ ∈ distances l ∧ 0 < d₀ ∧ ∀ d ∈ distances l, d₀≤d := by
  classical
  let h := distances_nonempty hc
  exact ⟨Nat.find h,Nat.find_spec h,distances_pos hs _ (Nat.find_spec h),
    fun _ hd => Nat.find_min' h hd⟩

def distanceGcd (xs : List ℕ) : ℕ := xs.foldr Nat.gcd 0

theorem distanceGcd_dvd {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : distanceGcd xs ∣ x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.gcd_dvd_left x (distanceGcd ys)
    · exact (Nat.gcd_dvd_right y (distanceGcd ys)).trans (ih h)

theorem distanceGcd_pos {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) (hp : 0<x) :
    0 < distanceGcd xs := by
  apply Nat.pos_of_ne_zero
  intro h
  have hh := distanceGcd_dvd hx
  rw [h] at hh
  exact hp.ne' (zero_dvd_iff.mp hh)

theorem witness_distanceGcd {M W : Type*} [Monoid M] [Monoid W]
    {L : Set W} {s : W →* M} {a z : W} (hL : WordSubst L s)
    (hright : s z*s a=s z) (hleft : s a*s z=s z) (xs : List ℕ)
    (hf : ∀ p ∈ xs, WitnessedCommute L a z p)
    (hex : ∃ p, p ∈ xs) : WitnessedCommute L a z (distanceGcd xs) := by
  obtain ⟨p,hp⟩ := hex
  have hw := hf p hp
  have h0 : WitnessedCommute L a z 0 := by
    simpa only [Nat.sub_self] using witnessedCommute_sub hL hright hleft (le_refl p) hw hw
  clear hw hp p
  induction xs with
  | nil => exact h0
  | cons p ps ih =>
    exact witnessedCommute_gcd hL hright hleft p (distanceGcd ps) (hf p (by simp))
      (ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)))

end P11.FixedTyping.BinaryCFG
