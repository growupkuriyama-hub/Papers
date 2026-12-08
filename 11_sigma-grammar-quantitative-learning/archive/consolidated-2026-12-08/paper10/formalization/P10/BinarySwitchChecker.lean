import P10.SemigroupDataDichotomy

namespace P10

/-- Binary skeleton of a switch context; hole names are represented
by distinct leaves, so choices on the two branches are independent. -/
inductive BinarySwitch (A : Type) : Type
  | fixed (x : A)
  | hole (base alternative : A)
  | fork (left right : BinarySwitch A)

namespace BinarySwitch

variable {A : Type}

def base (f : A → A → A) : BinarySwitch A → A
  | .fixed x => x
  | .hole x _ => x
  | .fork l r => f (l.base f) (r.base f)

def holes : BinarySwitch A → Nat
  | .fixed _ => 0
  | .hole _ _ => 1
  | .fork l r => l.holes+r.holes

def Choices : BinarySwitch A → Type
  | .fixed _ => PUnit
  | .hole _ _ => Bool
  | .fork l r => l.Choices × r.Choices

def emptyChoice : (t : BinarySwitch A) → t.Choices
  | .fixed _ => PUnit.unit
  | .hole _ _ => false
  | .fork l r => (l.emptyChoice,r.emptyChoice)

def used : (t : BinarySwitch A) → t.Choices → Bool
  | .fixed _,_ => false
  | .hole _ _,s => s
  | .fork l r,s => l.used s.1 || r.used s.2

def evaluate (f : A → A → A) : (t : BinarySwitch A) → t.Choices → A
  | .fixed x,_ => x
  | .hole x y,s => if (show Bool from s) = true then y else x
  | .fork l r,s => f (l.evaluate f s.1) (r.evaluate f s.2)

@[simp] theorem used_empty (t : BinarySwitch A) : t.used t.emptyChoice = false := by
  induction t <;> simp_all [used,emptyChoice]

theorem evaluate_unused (f : A → A → A) (t : BinarySwitch A) (s : t.Choices)
    (h : t.used s = false) : t.evaluate f s = t.base f := by
  induction t with
  | fixed => rfl
  | hole x y => simp only [used] at h; simp [evaluate,base,h]
  | fork l r hl hr =>
    simp only [used,Bool.or_eq_false_iff] at h
    simp only [evaluate,base,hl _ h.1,hr _ h.2]

@[simp] theorem evaluate_empty (f : A → A → A) (t : BinarySwitch A) :
    t.evaluate f t.emptyChoice = t.base f := t.evaluate_unused f _ t.used_empty

variable [DecidableEq A]
def combine (f : A → A → A) (x y : A) (L R : Finset A) : Finset A :=
  (L ×ˢ insert y R).image (fun p => f p.1 p.2) ∪
    (({x} : Finset A) ×ˢ R).image (fun p => f p.1 p.2)

theorem mem_combine (f : A → A → A) (x y z : A) (L R : Finset A) :
    z ∈ combine f x y L R ↔
      (∃ p ∈ L, ∃ q, (q = y ∨ q ∈ R) ∧ f p q=z) ∨ ∃ q ∈ R, f x q=z := by
  simp only [combine,Finset.mem_union,Finset.mem_image,Prod.exists,Finset.mem_product,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (⟨p,q,⟨hp,hq⟩,hz⟩ | ⟨p,q,⟨rfl,hq⟩,hz⟩)
    · exact Or.inl ⟨p,hp,q,hq,hz⟩
    · exact Or.inr ⟨q,hq,hz⟩
  · rintro (⟨p,hp,q,hq,hz⟩ | ⟨q,hq,hz⟩)
    · exact Or.inl ⟨p,q,⟨hp,hq⟩,hz⟩
    · exact Or.inr ⟨x,q,⟨rfl,hq⟩,hz⟩

def switched (f : A → A → A) : BinarySwitch A → Finset A
  | .fixed _ => ∅
  | .hole _ y => {y}
  | .fork l r => combine f (l.base f) (r.base f) (l.switched f) (r.switched f)

theorem switched_exact (f : A → A → A) (t : BinarySwitch A) (z : A) :
    z ∈ t.switched f ↔ ∃ s : t.Choices, t.used s = true ∧ t.evaluate f s = z := by
  induction t generalizing z with
  | fixed x =>
    simp only [switched,Finset.not_mem_empty,used,Bool.false_eq_true, false_and,
      exists_false]
  | hole x y =>
    constructor
    · intro hy
      exact ⟨true,rfl,(Finset.mem_singleton.mp hy).symm⟩
    · rintro ⟨s,hs,he⟩
      change s=true at hs
      subst s
      exact Finset.mem_singleton.mpr he.symm
  | fork l r hl hr =>
    change z ∈ combine f (l.base f) (r.base f) (l.switched f) (r.switched f) ↔ _
    rw [mem_combine]
    constructor
    · rintro (⟨p,hp,q,hq,hz⟩ | ⟨q,hq,hz⟩)
      · obtain ⟨s,hs,he⟩ := (hl p).mp hp
        rcases hq with rfl | hq
        · refine ⟨(s,r.emptyChoice), ?_, ?_⟩
          · simp [used,hs]
          · simpa only [evaluate,he,evaluate_empty] using hz
        · obtain ⟨s',hs',he'⟩ := (hr q).mp hq
          refine ⟨(s,s'), ?_, ?_⟩
          · simp [used,hs]
          · simpa only [evaluate,he,he'] using hz
      · obtain ⟨s',hs',he'⟩ := (hr q).mp hq
        refine ⟨(l.emptyChoice,s'), ?_, ?_⟩
        · simp [used,hs']
        · simpa only [evaluate,evaluate_empty,he'] using hz
    · rintro ⟨⟨s,s'⟩,hu,he⟩
      change f (l.evaluate f s) (r.evaluate f s')=z at he
      change (l.used s || r.used s') = true at hu
      by_cases h : l.used s = true
      · refine Or.inl ⟨_,(hl _).mpr ⟨s,h,rfl⟩,_,?_,he⟩
        cases h' : r.used s'
        · exact Or.inl (r.evaluate_unused f _ h')
        · exact Or.inr ((hr _).mpr ⟨s',h',rfl⟩)
      · have hs : l.used s=false := by cases h' : l.used s <;> simp_all
        have hs' : r.used s'=true := by simpa [hs] using hu
        exact Or.inr ⟨_,(hr _).mpr ⟨s',hs',rfl⟩,(l.evaluate_unused f s hs) ▸ he⟩

theorem switched_empty_of_zero (f : A → A → A) (t : BinarySwitch A)
    (h : t.holes=0) : t.switched f=∅ := by
  induction t with
  | fixed => rfl
  | hole => contradiction
  | fork l r hl hr =>
    change l.holes+r.holes=0 at h
    simp [switched,hl (by omega),hr (by omega),combine]

def Sensitive (f : A → A → A) (t : BinarySwitch A) : Prop :=
  t.base f ∉ t.switched f

theorem sensitive_fork_children (f : A → A → A) (l r : BinarySwitch A)
    (h : (.fork l r : BinarySwitch A).Sensitive f) : l.Sensitive f ∧ r.Sensitive f := by
  constructor
  · intro hL
    exact h ((mem_combine _ _ _ _ _ _).mpr (Or.inl ⟨_,hL,_,Or.inl rfl,rfl⟩))
  · intro hR
    exact h ((mem_combine _ _ _ _ _ _).mpr (Or.inr ⟨_,hR,rfl⟩))

def Allowed (R : A → A → Prop) : BinarySwitch A → Prop
  | .fixed _ => True
  | .hole x y => R x y
  | .fork l r => l.Allowed R ∧ r.Allowed R

/-- A finite table of capped maxima is a certificate once seed and
transition inequalities hold. No claim of completeness of an unverified
search procedure is required to deduce a certified upper bound. -/
structure CappedCertificate (f : A → A → A) (R : A → A → Prop) (cap : Nat) where
  bound : A → Finset A → Nat
  leaf : ∀ x y, R x y → x ≠ y → min cap 1 ≤ bound x {y}
  step : ∀ x y L R', (L = ∅ ∨ 0 < bound x L) →
    (R' = ∅ ∨ 0 < bound y R') → f x y ∉ combine f x y L R' →
    min cap (bound x L + bound y R') ≤ bound (f x y) (combine f x y L R')
  below : ∀ x L, x ∉ L → bound x L < cap

theorem CappedCertificate.sound (f : A → A → A) (R : A → A → Prop)
    (cap : Nat) (cert : CappedCertificate f R cap)
    (t : BinarySwitch A) (hA : t.Allowed R) (hS : t.Sensitive f) :
    t.holes ≤ cert.bound (t.base f) (t.switched f) := by
  induction t with
  | fixed => exact Nat.zero_le _
  | hole x y =>
    have hn : x ≠ y := fun h => hS (Finset.mem_singleton.mpr h)
    have hh := cert.leaf x y hA hn
    have ht := cert.below x {y} hS
    change 1 ≤ cert.bound x {y}
    omega
  | fork l r hl hr =>
    have hs := sensitive_fork_children _ _ _ hS
    have hl' := hl hA.1 hs.1
    have hr' := hr hA.2 hs.2
    have guard (t : BinarySwitch A) (ht : t.holes ≤ cert.bound (t.base f) (t.switched f)) :
        t.switched f=∅ ∨ 0 < cert.bound (t.base f) (t.switched f) := by
      by_cases hz : t.holes=0
      · exact Or.inl (t.switched_empty_of_zero f hz)
      · exact Or.inr (lt_of_lt_of_le (Nat.pos_of_ne_zero hz) ht)
    have hb := cert.step _ _ _ _ (guard l hl') (guard r hr') hS
    have ht := cert.below _ _ hS
    change cert.bound (f (l.base f) (r.base f)) (combine f (l.base f) (r.base f) (l.switched f) (r.switched f)) < cap at ht
    change l.holes+r.holes ≤ cert.bound (f (l.base f) (r.base f))
      (combine f (l.base f) (r.base f) (l.switched f) (r.switched f))
    omega

theorem CappedCertificate.hole_bound (f : A → A → A) (R : A → A → Prop)
    (cap : Nat) (cert : CappedCertificate f R cap)
    (t : BinarySwitch A) (hA : t.Allowed R) (hS : t.Sensitive f) :
    t.holes < cap :=
  (cert.sound f R cap t hA hS).trans_lt (cert.below _ _ hS)

end BinarySwitch
end P10
