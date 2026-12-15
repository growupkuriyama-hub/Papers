import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Encodable.Basic

namespace KuriyamaMathlib.Foundation

universe u v w

/-- A many-sorted context model. Its laws are hypotheses of the
    signature/typing interface, not assumed conclusions about any code. -/
structure ContextModel (S : Type u) (O : S → Type v) (B : S → Type w) (obs : S) where
  typeOf : (i : S) → O i → B i
  generated : (i : S) → Set (O i)
  context : (i : S) → Set (O i → O obs)
  respects : ∀ {i c x y}, c ∈ context i → typeOf i x = typeOf i y →
    typeOf obs (c x) = typeOf obs (c y)

namespace ContextModel

variable {S : Type u} {O : S → Type v} {B : S → Type w} {obs : S}
variable (M : ContextModel S O B obs)

def dist (L : Set (O obs)) {i : S} (x : O i) : Set (O i → O obs) :=
  {c | c ∈ M.context i ∧ c x ∈ L}

def Substitutable (L : Set (O obs)) : Prop :=
  ∀ {i} {x y : O i}, x ∈ M.generated i → y ∈ M.generated i →
    M.typeOf i x = M.typeOf i y →
    (M.dist L x ∩ M.dist L y).Nonempty → M.dist L x = M.dist L y

def fibreFilter (L : Set (O obs)) (F : Set (B obs)) : Set (O obs) :=
  L ∩ M.typeOf obs ⁻¹' F

theorem filter_substitutable {L : Set (O obs)} (hL : M.Substitutable L) (F : Set (B obs)) :
    M.Substitutable (M.fibreFilter L F) := by
  intro i x y hx hy hxy hh
  obtain ⟨c, ⟨hc, hcx⟩, _, hcy⟩ := hh
  have he := hL hx hy hxy ⟨c, ⟨hc, hcx.1⟩, ⟨hc, hcy.1⟩⟩
  ext d
  constructor
  · rintro ⟨hd, hdx⟩
    have hdy : d ∈ M.dist L y := he ▸ (show d ∈ M.dist L x from ⟨hd, hdx.1⟩)
    have ht := M.respects hd hxy
    exact ⟨hd, hdy.2, (show M.typeOf obs (d y) ∈ F from ht ▸ hdx.2)⟩
  · rintro ⟨hd, hdy⟩
    have hdx : d ∈ M.dist L x := he.symm ▸ (show d ∈ M.dist L y from ⟨hd, hdy.1⟩)
    have ht := M.respects hd hxy
    exact ⟨hd, hdx.2, (show M.typeOf obs (d x) ∈ F from ht.symm ▸ hdy.2)⟩

end ContextModel

section Evidence
variable {T : Type u} {H : Type v}

def CharSample (hyp : Set T → H) (language : H → Set T) (L K : Set T) : Prop :=
  K.Finite ∧ K ⊆ L ∧
  ∀ D : Set T, D.Finite → K ⊆ D → D ⊆ L → language (hyp D) = L

def SemanticLock (hyp : List T → H) (language : H → Set T) (L : Set T)
    (s : List T) : Prop :=
  (∀ x ∈ s, x ∈ L) ∧ language (hyp s) = L ∧
  ∀ e : List T, (∀ x ∈ e, x ∈ L) → language (hyp (s ++ e)) = L

def IsText (L : Set T) (t : Nat → T) : Prop :=
  ∀ x, x ∈ L ↔ ∃ n, t n = x

def textPrefix (t : Nat → T) (n : Nat) : List T :=
  List.ofFn fun i : Fin n => t i.val

def TxtExOn (hyp : List T → H) (language : H → Set T) (L : Set T) : Prop :=
  ∀ t, IsText L t → ∃ h, language h = L ∧
    ∃ N : Nat, ∀ n ≥ N, hyp (textPrefix t n) = h

/-- Every nonempty language of effectively encoded objects admits a text;
    the text itself need not be computable. -/
theorem text_exists [Encodable T] {L : Set T} (h : L.Nonempty) : ∃ t, IsText L t := by
  classical
  obtain ⟨x₀, hx₀⟩ := h
  let t (n : Nat) : T :=
    match Encodable.decode (α := T) n with
    | some x => if x ∈ L then x else x₀
    | none => x₀
  refine ⟨t, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    refine ⟨Encodable.encode x, ?_⟩
    simp [t, Encodable.encodek, hx]
  · rintro ⟨n, hn⟩
    subst x
    dsimp [t]
    split
    · split
      · assumption
      · exact hx₀
    · exact hx₀

-- The textPrefix identities specialize the same prepend construction as Paper 10
-- (P10/Evidence.lean); the lemmas below concern arbitrary proper sublanguages
-- and semantic, not syntactic, locks.
def prepend (s : List T) (t : Nat → T) (i : Nat) : T :=
  if hi : i < s.length then s[i] else t (i - s.length)

theorem prepend_isText {L : Set T} {s : List T} {t : Nat → T}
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

theorem characteristic_exclusion {hyp : Set T → H} {language : H → Set T}
    {L L' K K' : Set T} (hsub : L' ⊆ L) (hne : (L \ L').Nonempty)
    (hk : CharSample hyp language L K) (hk' : CharSample hyp language L' K') :
    (K ∩ (L \ L')).Nonempty := by
  by_contra hno
  have hs : K ⊆ L' := by
    intro x hx
    by_contra hx'
    exact hno ⟨x, hx, hk.2.1 hx, hx'⟩
  have ha := hk.2.2 _ (hk.1.union hk'.1) Set.subset_union_left
    (Set.union_subset hk.2.1 (hk'.2.1.trans hsub))
  have hb := hk'.2.2 _ (hk.1.union hk'.1) Set.subset_union_right
    (Set.union_subset hs hk'.2.1)
  obtain ⟨x, hx, hx'⟩ := hne
  exact hx' ((ha.symm.trans hb) ▸ hx)

theorem semantic_lock_exclusion [Encodable T] {hyp : List T → H} {language : H → Set T}
    {L L' : Set T} {s : List T} (hsub : L' ⊆ L) (hne : (L \ L').Nonempty)
    (hpos : L'.Nonempty) (hlock : SemanticLock hyp language L s)
    (hlearn : TxtExOn hyp language L') :
    ∃ x ∈ s, x ∈ L \ L' := by
  by_contra hno
  have hs : ∀ x ∈ s, x ∈ L' := by
    intro x hx
    by_contra hx'
    exact hno ⟨x, hx, hlock.1 x hx, hx'⟩
  obtain ⟨t, ht⟩ := text_exists hpos
  obtain ⟨h, hh, N, hN⟩ := hlearn _ (prepend_isText hs ht)
  have hp := hN (s.length + N) (by omega)
  rw [prefix_prepend] at hp
  have he : ∀ x ∈ textPrefix t N, x ∈ L := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    exact hsub ((ht x).mpr ⟨i.val, hi⟩)
  have heq : L = L' := (hlock.2.2 _ he).symm.trans (congrArg language hp |>.trans hh)
  obtain ⟨x, hx, hx'⟩ := hne
  exact hx' (heq ▸ hx)

end Evidence
end KuriyamaMathlib.Foundation
