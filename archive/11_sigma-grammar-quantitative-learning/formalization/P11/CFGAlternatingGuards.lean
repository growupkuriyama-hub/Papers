import P11.CFGSeedLayout

/-! The literal disjoint-guard argument for macro-seeds.
An unchanged seed of length at least two supplies distinct guard
letters to two neighboring changes, even if all physical gaps are empty. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A}

def AllA (a : A) (w : List A) : Prop := ∀ b ∈ w, b=a
def Starts (a : A) (w : List A) : Prop := ∃ t, w=a::t
def Ends (a : A) (w : List A) : Prop := ∃ t, w=t++[a]

/-- A literal factorization carrying q disjoint guarded nonpure factors. -/
inductive Guards (a : A) : ℕ → List A → Prop
  | zero (w) : Guards a 0 w
  | suc {q} (pre x tail : List A) :
      (∃ b ∈ x, b ≠ a) → Guards a q tail →
      Guards a (q+1) (pre ++ [a] ++ x ++ [a] ++ tail)

theorem Guards.length_bound {a : A} {q : ℕ} {w : List A} (h : Guards a q w) :
    3*q ≤ w.length := by
  induction h with
  | zero => simp
  | suc pre x tail hx _ ih =>
    obtain ⟨b,hb,_⟩ := hx
    have hp : 0 < x.length := List.length_pos_of_mem hb
    simp only [List.length_append,List.length_singleton]
    omega

theorem allA_append {a : A} {l r : List A} (hl : AllA a l) (hr : AllA a r) :
    AllA a (l++r) := fun b hb => (List.mem_append.mp hb).elim (hl b) (hr b)

theorem starts_of_pure {a : A} {w : List A} (h : AllA a w) (hne : 0 < w.length) :
    ∃ t, w=a::t ∧ AllA a t := by
  cases w with
  | nil => simp at hne
  | cons b bs =>
    have hb := h b (by simp)
    exact ⟨bs,by rw [hb],fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem ends_of_pure {a : A} {w : List A} (h : AllA a w) (hne : 0 < w.length) :
    Ends a w := by
  have hr : AllA a w.reverse := fun x hx => h x (List.mem_reverse.mp hx)
  obtain ⟨t,ht,_⟩ := starts_of_pure hr (by simpa using hne)
  exact ⟨t.reverse,by simpa using congrArg List.reverse ht⟩

namespace Layout

def GoodFrame (a : A) (x : Frame G) : Prop :=
  AllA a (oldGap x.1) ∧ AllA a (x.2.word false) ∧
    2 ≤ (x.2.word false).length ∧ ∃ b ∈ x.2.word true, b ≠ a

/-- Leave the first seed unchanged, then replace seeds numbered
1, 3, ..., 2q-1 in zero-based indexing. -/
def oddPick (q i : ℕ) : Bool := decide (i%2=1 ∧ i<2*q)

def alternateBody : ℕ → List (Frame G) → List A
  | 0, xs => seedBody (fun _ => false) xs 0
  | k+1, x::y::xs =>
    oldGap x.1 ++ x.2.word true ++ oldGap y.1 ++ y.2.word false ++ alternateBody k xs
  | _+1, xs => seedBody (fun _ => false) xs 0

private theorem seedBody_off (f : ℕ → Bool) (xs : List (Frame G)) (i : ℕ)
    (h : ∀ j ≥ i, f j = false) :
    seedBody f xs i = seedBody (fun _ => false) xs 0 := by
  have hn (l : List (Frame G)) (i j : ℕ) (h : ∀ j ≥ i, f j = false) :
      seedBody f l i = seedBody (fun _ => false) l j := by
    induction l generalizing i j with
    | nil => rfl
    | cons x xs ih =>
      simp only [seedBody, h i (le_refl i), ih (i+1) (j+1) (fun z hz => h z (by omega))]
  exact hn xs i 0 h

theorem seedBody_oddPick (xs : List (Frame G)) (q k : ℕ) (hl : 2*q ≤ xs.length) :
    seedBody (oddPick (k+q)) xs (2*k+1) = alternateBody q xs := by
  induction q generalizing xs k with
  | zero =>
    exact seedBody_off _ xs _ (fun j hj => decide_eq_false (by
      simp only [Nat.add_zero]
      omega))
  | succ q ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      cases xs with
      | nil => simp at hl; omega
      | cons y xs =>
        have h₁ : oddPick (k+(q+1)) (2*k+1)=true := decide_eq_true (by omega)
        have h₂ : oddPick (k+(q+1)) (2*k+1+1)=false := decide_eq_false (by omega)
        have hx : 2*q ≤ xs.length := by simp only [List.length_cons] at hl; omega
        have he : seedBody (oddPick (k+(q+1))) xs (2*k+1+1+1) = alternateBody q xs := by
          simpa only [show k+1+q=k+(q+1) by omega,
            show 2*(k+1)+1=2*k+1+1+1 by omega] using ih xs (k+1) hx
        simp only [seedBody,alternateBody,h₁,h₂,he,List.append_assoc]

private theorem oldBody_pure {a : A} (xs : List (Frame G)) (i : ℕ)
    (h : ∀ x ∈ xs, GoodFrame a x) : AllA a (seedBody (fun _ => false) xs i) := by
  induction xs generalizing i with
  | nil => simp [seedBody,AllA]
  | cons x xs ih =>
    obtain ⟨hg,hs,_,_⟩ := h x (by simp)
    exact allA_append (allA_append hg hs)
      (ih (i+1) (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem alternate_guards {a : A} (xs : List (Frame G)) (q : ℕ)
    (h : ∀ x ∈ xs, GoodFrame a x) (hl : 2*q ≤ xs.length)
    (carry suffix : List A) (hc : AllA a carry) (hc₀ : 0 < carry.length)
    (hs : AllA a suffix) :
    Guards a q (carry ++ alternateBody q xs ++ suffix) ∧
      Ends a (carry ++ alternateBody q xs ++ suffix) := by
  induction q generalizing xs carry with
  | zero =>
    refine ⟨.zero _, ends_of_pure (allA_append (allA_append hc ?_) hs) ?_⟩
    · exact oldBody_pure xs 0 h
    · simp only [List.length_append]
      omega
  | succ q ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      cases xs with
      | nil => simp at hl; omega
      | cons y xs =>
        obtain ⟨hx,_,_,hn⟩ := h x (by simp)
        obtain ⟨hy,hy',hy₂,_⟩ := h y (by simp)
        obtain ⟨pre,hpre⟩ := ends_of_pure (allA_append hc hx) (by
          simp only [List.length_append]; omega)
        obtain ⟨r,hr,hpr⟩ := starts_of_pure (allA_append hy hy') (by
          simp only [List.length_append]; omega)
        have hrlen : 0 < r.length := by
          have he := congrArg List.length hr
          simp only [List.length_append,List.length_cons] at he
          omega
        have hl' : 2*q ≤ xs.length := by simp only [List.length_cons] at hl; omega
        have htail := ih xs (fun z hz => h z (by simp [hz])) hl' r hpr hrlen
        obtain ⟨htail,⟨t,ht⟩⟩ := htail
        have he : carry ++ alternateBody (q+1) (x::y::xs) ++ suffix =
            pre ++ [a] ++ x.2.word true ++ [a] ++ (r ++ alternateBody q xs ++ suffix) := by
          calc
            _ = (carry ++ oldGap x.1) ++ x.2.word true ++
                (oldGap y.1 ++ y.2.word false) ++ (alternateBody q xs ++ suffix) := by
              simp only [alternateBody,List.append_assoc]
            _ = _ := by rw [hpre,hr]; simp only [List.singleton_append,List.cons_append,List.nil_append,List.append_assoc]
        refine ⟨he.symm ▸ Guards.suc pre _ _ hn htail,?_⟩
        rw [he,ht]
        exact ⟨pre ++ [a] ++ x.2.word true ++ [a] ++ t, by simp only [List.append_assoc]⟩

theorem macroWord_guards (w : Layout G) (a : A) (q : ℕ)
    (hn : 2*q ≤ w.middle.length)
    (h : ∀ x ∈ w.middle, GoodFrame a x)
    (hf : AllA a (oldGap w.front ++ w.first.word false))
    (hp : 0 < (oldGap w.front ++ w.first.word false).length)
    (hs : AllA a (oldGap w.back)) :
    Starts a (w.seedWord (oddPick q) 0) ∧ Ends a (w.seedWord (oddPick q) 0) ∧
      Guards a q (w.seedWord (oddPick q) 0) := by
  have hl : seedBody (oddPick q) w.middle 1 = alternateBody q w.middle := by
    simpa only [Nat.zero_add,Nat.mul_zero] using seedBody_oddPick w.middle q 0 hn
  have h0 : oddPick q 0=false := rfl
  unfold seedWord
  rw [h0,hl]
  obtain ⟨hg,he⟩ := alternate_guards w.middle q h hn _ _ hf hp hs
  refine ⟨?_,he,hg⟩
  obtain ⟨t,ht,_⟩ := starts_of_pure hf hp
  rw [ht]
  exact ⟨_,rfl⟩

end Layout
end P11.FixedTyping.BinaryCFG
