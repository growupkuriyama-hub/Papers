import P11.CFGBaseSeeds
import P11.PositiveTyping

/-! Install exactly the first requested eligible seed occurrences.
The choice is made at actual nonoverlapping parse occurrences,
with all other derivation subtrees unchanged. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

abbrev SeedChoice (G : BinaryCFG N A) := {Y : N} → Parse G Y → Option (Parse G Y)

namespace Mark

def hits (pick : SeedChoice G) : {X : N} → {p : Parse G X} → Mark G p → ℕ
  | _, _, .atRoot p _ => if (pick p).isSome then 1 else 0
  | _, _, .unit m => hits pick m
  | _, _, .left m => hits pick m
  | _, _, .right m => hits pick m
  | _, _, .both m n => hits pick m + hits pick n

def replaceFirst (pick : SeedChoice G) : {X : N} → {p : Parse G X} → Mark G p → ℕ → Parse G X
  | _, _, .atRoot p _, i => if i=0 then p else (pick p).getD p
  | _, _, .unit (h := h) m, i => .unit h (replaceFirst pick m i)
  | _, _, .left (h := h) (q := q) m, i => .fork h (replaceFirst pick m i) q
  | _, _, .right (h := h) (p := p) m, i => .fork h p (replaceFirst pick m i)
  | _, _, .both (h := h) m n, i =>
    .fork h (replaceFirst pick m i) (replaceFirst pick n (i-hits pick m))

theorem hits_eq_countP (pick : SeedChoice G) {p : Parse G X} (m : Mark G p) :
    m.hits pick = m.selected.countP (fun v => (pick v.2.before).isSome) := by
  induction m with
  | atRoot p q => simp [hits,selected,List.countP_cons]
  | unit _ ih => exact ih
  | left _ ih => exact ih
  | right _ ih => exact ih
  | both _ _ h₁ h₂ => simp [hits,selected,List.countP_append,h₁,h₂]

theorem replaceFirst_length (pick : SeedChoice G) {p : Parse G X} (m : Mark G p)
    (h : ∀ v ∈ m.selected, ∀ t, pick v.2.before = some t →
      t.yield.length ≤ v.2.before.yield.length) (i : ℕ) :
    (m.replaceFirst pick i).yield.length ≤ p.yield.length := by
  induction m generalizing i with
  | @atRoot X p q =>
    by_cases hz : i=0
    · simp [replaceFirst,hz]
    cases hq : pick p with
    | none => simp [replaceFirst,hz,hq]
    | some u =>
      have hh := h ⟨X,⟨p,q⟩⟩ (by simp [selected]) u hq
      simpa [replaceFirst,hz,hq] using hh
  | unit _ ih => exact ih h i
  | left _ ih =>
    simp only [replaceFirst, Parse.yield, List.length_append]
    exact Nat.add_le_add_right (ih h i) _
  | right _ ih =>
    simp only [replaceFirst, Parse.yield, List.length_append]
    exact Nat.add_le_add_left (ih h i) _
  | both _ _ ih₁ ih₂ =>
    simp only [replaceFirst, Parse.yield, List.length_append]
    exact Nat.add_le_add
      (ih₁ (fun z hz => h z (List.mem_append_left _ hz)) i)
      (ih₂ (fun z hz => h z (List.mem_append_right _ hz)) _)

end Mark

namespace Parse

theorem pure_word_type {M : Type*} [Monoid M] (s : FreeMonoid A →* M) {a : A} {e : M}
    (ha : s (FreeMonoid.of a)=e) (he : e*e=e) (p : Parse G X) (hp : p.Pure a) :
    s (ofList p.yield)=e := by
  induction p with
  | @leaf X b h =>
    have heb : b=a := hp b (by simp [yield])
    subst b
    exact ha
  | unit _ _ ih => exact ih hp
  | fork _ l r ihl ihr =>
    have hl : l.Pure a := fun x hx => hp x (List.mem_append_left _ hx)
    have hr : r.Pure a := fun x hx => hp x (List.mem_append_right _ hx)
    simp only [yield,ofList_append,map_mul,ihl hl,ihr hr,he]

end Parse

section TypeCount

variable {M : Type*} [Monoid M]

/-- In a nonempty subtree, zero installations leave the pure type e;
positive installation counts contribute powers of the common type k. -/
def installedType (e k : M) (n : ℕ) := if n=0 then e else k^n

theorem installedType_mul {e k : M} (he : e*e=e) (hL : e*k=k) (hR : k*e=k) (i j : ℕ) :
    installedType e k i * installedType e k j = installedType e k (i+j) := by
  cases i with
  | zero =>
    cases j with
    | zero => simpa [installedType] using he
    | succ j =>
      simp only [installedType,Nat.succ_ne_zero, ↓reduceIte,Nat.zero_add]
      rw [pow_succ',← mul_assoc,hL]
  | succ i =>
    cases j with
    | zero =>
      simp only [installedType,Nat.succ_ne_zero, ↓reduceIte,Nat.add_zero]
      rw [pow_succ,mul_assoc,hR]
    | succ j =>
      have hn : i+1+(j+1) ≠ 0 := by omega
      simpa only [installedType,Nat.succ_ne_zero, hn, ↓reduceIte] using (pow_add k (i+1) (j+1)).symm

namespace Mark

theorem replaceFirst_type (pick : SeedChoice G) {p : Parse G X} (m : Mark G p)
    (s : FreeMonoid A →* M) {a : A} {e k : M}
    (ha : s (FreeMonoid.of a)=e) (he : e*e=e) (hL : e*k=k) (hR : k*e=k)
    (h : ∀ {Y} (x y : Parse G Y), pick x = some y → s (ofList y.yield)=k)
    (hp : p.Pure a) (i : ℕ) :
    s (ofList (m.replaceFirst pick i).yield) = installedType e k (min i (m.hits pick)) := by
  induction m generalizing i with
  | atRoot x q =>
    by_cases hz : i=0
    · simp [replaceFirst,hz,installedType,x.pure_word_type s ha he hp]
    cases hq : pick x with
    | none => simp [replaceFirst,hits,hq,hz,installedType,x.pure_word_type s ha he hp]
    | some x' =>
      have hmin : min i 1 = 1 := Nat.min_eq_right (by omega)
      simp [replaceFirst,hits,hq,hz,hmin,installedType,h x x' hq]
  | unit _ ih => exact ih hp i
  | @left X Y Z hxy p q m ih =>
    have hl : p.Pure a := fun x hx => hp x (List.mem_append_left _ hx)
    have hr : q.Pure a := fun x hx => hp x (List.mem_append_right _ hx)
    simp only [replaceFirst,Parse.yield,ofList_append,map_mul,ih hl,
      q.pure_word_type s ha he hr,hits]
    simpa only [installedType, Nat.add_zero, ↓reduceIte] using
      installedType_mul he hL hR (min i (m.hits pick)) 0
  | @right X Y Z hxy p q m ih =>
    have hl : p.Pure a := fun x hx => hp x (List.mem_append_left _ hx)
    have hr : q.Pure a := fun x hx => hp x (List.mem_append_right _ hx)
    simp only [replaceFirst,Parse.yield,ofList_append,map_mul,p.pure_word_type s ha he hl,ih hr,hits]
    simpa only [installedType,Nat.zero_add, ↓reduceIte] using
      installedType_mul he hL hR 0 (min i (m.hits pick))
  | @both X Y Z hxy p q m n ih₁ ih₂ =>
    have hl : p.Pure a := fun x hx => hp x (List.mem_append_left _ hx)
    have hr : q.Pure a := fun x hx => hp x (List.mem_append_right _ hx)
    simp only [replaceFirst,Parse.yield,ofList_append,map_mul,ih₁ hl,ih₂ hr,hits]
    rw [installedType_mul he hL hR]
    congr 1
    omega

end Mark
end TypeCount
end P11.FixedTyping.BinaryCFG
