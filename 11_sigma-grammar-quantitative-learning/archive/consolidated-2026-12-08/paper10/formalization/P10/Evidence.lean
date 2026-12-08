import Mathlib.Data.Set.Finite.Basic

namespace P10

universe u v
abbrev Language (T : Type u) := Set T

def CharSample (hyp : Set T → H) (language : H → Language T)
    (L K : Language T) : Prop :=
  K.Finite ∧ K ⊆ L ∧
    ∀ S : Set T, S.Finite → K ⊆ S → S ⊆ L → language (hyp S) = L

def Locking (hyp : List T → H) (language : H → Language T)
    (L : Language T) (s : List T) : Prop :=
  (∀ x ∈ s, x ∈ L) ∧ language (hyp s) = L ∧
    ∀ e : List T, (∀ x ∈ e, x ∈ L) → hyp (s ++ e) = hyp s

def IsText (L : Language T) (t : Nat → T) : Prop :=
  ∀ x, x ∈ L ↔ ∃ n, t n = x

def TxtExOn (hyp : List T → H) (language : H → Language T)
    (L : Language T) : Prop :=
  ∀ t, IsText L t → ∃ h, language h = L ∧
    ∃ N : Nat, ∀ n ≥ N, hyp (List.ofFn fun i : Fin n => t i.val) = h

def textPrefix (t : Nat → T) (n : Nat) : List T :=
  List.ofFn fun i : Fin n => t i.val

def prepend (s : List T) (t : Nat → T) (i : Nat) : T :=
  if hi : i < s.length then s[i] else t (i - s.length)

theorem prepend_isText {L : Language T} {s : List T} {t : Nat → T}
    (hs : ∀ x ∈ s, x ∈ L) (ht : IsText L t) :
    IsText L (prepend s t) := by
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := (ht x).mp hx
    refine ⟨s.length + n, ?_⟩
    have h : ¬ s.length + n < s.length := by omega
    simpa [prepend, h] using hn
  · rintro ⟨n, rfl⟩
    by_cases h : n < s.length
    · simpa only [prepend, dif_pos h] using hs s[n] (List.getElem_mem h)
    · simpa only [prepend, dif_neg h] using (ht _).mpr ⟨n - s.length, rfl⟩

theorem prefix_prepend (s : List T) (t : Nat → T) (n : Nat) :
    textPrefix (prepend s t) (s.length + n) = s ++ textPrefix t n := by
  apply List.ext_getElem
  · simp [textPrefix]
  · intro i hi hj
    simp only [textPrefix, List.getElem_ofFn]
    by_cases h : i < s.length
    · rw [List.getElem_append_left h]
      simp [prepend, h]
    · rw [List.getElem_append_right (Nat.le_of_not_gt h), List.getElem_ofFn]
      simp [prepend, h]

theorem charSample_exclusion {L : Language T} {b : T} {K J : Set T}
    {hyp : Set T → H} {language : H → Language T} (hb : b ∈ L)
    (hK : CharSample hyp language L K)
    (hJ : CharSample hyp language (L \ {b}) J) :
    b ∈ K := by
  by_contra ha
  have hsub : K ⊆ L \ {b} := by
    intro x hx
    exact ⟨hK.2.1 hx, by
      intro he
      exact ha ((Set.mem_singleton_iff.mp he) ▸ hx)⟩
  have hu : (K ∪ J).Finite := hK.1.union hJ.1
  have hx := hK.2.2 (K ∪ J) hu Set.subset_union_left
    (Set.union_subset hK.2.1 (hJ.2.1.trans Set.diff_subset))
  have hy := hJ.2.2 (K ∪ J) hu Set.subset_union_right
    (Set.union_subset hsub hJ.2.1)
  have he : b ∈ L \ {b} := (hx.symm.trans hy) ▸ hb
  exact he.2 (Set.mem_singleton b)

theorem locking_exclusion {L : Language T} {b : T} {s : List T}
    {hyp : List T → H} {language : H → Language T} (hb : b ∈ L)
    (hs : Locking hyp language L s)
    (hex : TxtExOn hyp language (L \ {b}))
    (ht : ∃ t, IsText (L \ {b}) t) :
    b ∈ s := by
  by_contra hn
  obtain ⟨t, ht⟩ := ht
  have hs' : ∀ x ∈ s, x ∈ L \ {b} := by
    intro x hx
    refine ⟨hs.1 x hx, ?_⟩
    intro he
    have he' : x = b := Set.mem_singleton_iff.mp he
    exact hn (he' ▸ hx)
  obtain ⟨h, hh, N, hN⟩ := hex (prepend s t) (prepend_isText hs' ht)
  have hp : hyp (textPrefix (prepend s t) (s.length + N)) = h :=
    hN _ (by omega)
  rw [prefix_prepend] at hp
  have he : ∀ x ∈ textPrefix t N, x ∈ L := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    exact ((ht x).mpr ⟨i.val, hi⟩).1
  have hEq : language (hyp s) = L \ {b} := by rw [← hs.2.2 _ he, hp, hh]
  have hx : b ∈ L \ {b} := (hs.2.1.symm.trans hEq) ▸ hb
  exact hx.2 (Set.mem_singleton b)

end P10
