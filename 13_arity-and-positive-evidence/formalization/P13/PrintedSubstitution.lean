import P13.GeneralOperator

/-! Definition 2.1 in the form printed since 28 December 2026: types, distributions and the
equivalence ≡_{L,s} are defined for all tuples of words, and substitutability restricts
only the tuples of nonempty words. A tuple is a list of words, and a d-context is
the list v₀,…,v_d of the words around the holes. -/
namespace P13.Printed

open P11.FixedTyping P13.General
open P13.TupleContext hiding fill

variable {A S : Type*} [Semigroup S]

/-- Definition 2.1(a): the inner words v₁,…,v_{d-1} are nonempty. -/
def IsContext (d : ℕ) (E : Tup A) : Prop := E.length = d+1 ∧ Inner E

/-- D_L(x) for a tuple of arbitrary words. -/
def dist (L : Set (List A)) (x : Tup A) : Set (Tup A) := {E | IsContext x.length E ∧ fill E x ∈ L}

/-- The type of a tuple; an empty component has the fresh identity as its type. -/
noncomputable abbrev ty (s : PosWord A →ₙ* S) (x : Tup A) : List (WithOne S) := typ (ofHom s) x

/-- Definition 2.1(b): x ≡_{L,s} y. -/
def Equiv (s : PosWord A →ₙ* S) (L : Set (List A)) (x y : Tup A) : Prop :=
  ty s x = ty s y ∧ dist L x = dist L y

/-- Definition 2.1(c): the class Sub_d(s). -/
def Sub (s : PosWord A →ₙ* S) (d : ℕ) : Set (Set (List A)) :=
  {L | ∀ x y : Tup A, x.length = d → y.length = d → Pos x → Pos y → ty s x = ty s y →
    (∃ E, IsContext d E ∧ fill E x ∈ L ∧ fill E y ∈ L) → Equiv s L x y}

/-- Definition 2.1(d). -/
def Promise (s : PosWord A →ₙ* S) (h : ℕ) : Set (Set (List A)) :=
  {L | ∀ d, 1 ≤ d → d ≤ h → L ∈ Sub s d}

variable {s : PosWord A →ₙ* S} {L : Set (List A)}

theorem equiv_iff {x y : Tup A} : Equiv s L x y ↔ TEq (ofHom s) L x y := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun D hD hi => ?_⟩
    have e : D ∈ dist L x ↔ D ∈ dist L y := by rw [h2]
    have hy : D.length = y.length + 1 := by rw [← typ_len h1]; exact hD
    exact ⟨fun h => (e.mp ⟨⟨hD, hi⟩, h⟩).2, fun h => (e.mpr ⟨⟨hy, hi⟩, h⟩).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, Set.ext fun D => ?_⟩
    have hl := typ_len h1
    constructor
    · rintro ⟨⟨hD, hi⟩, h⟩
      exact ⟨⟨by rw [← hl]; exact hD, hi⟩, (h2 D hD hi).mp h⟩
    · rintro ⟨⟨hD, hi⟩, h⟩
      have hD' : D.length = x.length + 1 := by rw [hl]; exact hD
      exact ⟨⟨hD', hi⟩, (h2 D hD' hi).mpr h⟩

theorem Equiv.refl (x : Tup A) : Equiv s L x x := ⟨rfl, rfl⟩

theorem Equiv.symm {x y : Tup A} (h : Equiv s L x y) : Equiv s L y x := ⟨h.1.symm, h.2.symm⟩

theorem Equiv.trans {x y z : Tup A} (h : Equiv s L x y) (h' : Equiv s L y z) : Equiv s L x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem forall_pair {x y : Tup A} (hx : Pos x) (hy : Pos y) (h : ty s x = ty s y) :
    List.Forall₂ (fun a b => a ≠ [] ∧ b ≠ [] ∧ (ofHom s).ty a = (ofHom s).ty b) x y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => exact .nil
    | cons b y => simp [ty, typ] at h
  | cons a x ih => cases y with
    | nil => simp [ty, typ] at h
    | cons b y =>
      simp only [ty, typ, List.map_cons, List.cons.injEq] at h
      exact .cons ⟨hx a (by simp), hy b (by simp), h.1⟩
        (ih (fun u hu => hx u (by simp [hu])) (fun u hu => hy u (by simp [hu])) h.2)

theorem pair_props {x y : Tup A}
    (h : List.Forall₂ (fun a b => a ≠ [] ∧ b ≠ [] ∧ (ofHom s).ty a = (ofHom s).ty b) x y) :
    Pos x ∧ Pos y ∧ ty s x = ty s y := by
  induction h with
  | nil => exact ⟨by intro u hu; simp at hu, by intro u hu; simp at hu, rfl⟩
  | cons h _ ih =>
    refine ⟨?_, ?_, by simp only [ty, typ, List.map_cons, h.2.2]; exact congrArg _ ih.2.2⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h.1
      · exact ih.1 u hu
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h.2.1
      · exact ih.2.1 u hu

theorem sub_iff_subD {d : ℕ} : L ∈ Sub s d ↔ SubD (ofHom s) L d := by
  constructor
  · intro h x y hx hxy v w hv hw iv iw a1 a2 a3
    obtain ⟨px, py, ht⟩ := pair_props hxy
    have := equiv_iff.mp (h x y hx (by rw [← typ_len ht]; exact hx) px py ht ⟨v, ⟨hv, iv⟩, a1, a2⟩)
    exact (this.2 w (by rw [hx]; exact hw) iw).mp a3
  · rintro h x y hx hy px py ht ⟨E, ⟨hE, iE⟩, a1, a2⟩
    refine equiv_iff.mpr ⟨ht, fun D hD iD => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · exact h x y hx (forall_pair px py ht) E D hE (by rw [← hx]; exact hD) iE iD a1 a2 h'
    · exact h y x hy (forall_pair py px ht.symm) E D hE (by rw [← hx]; exact hD) iE iD a2 a1 h'

/-- The words of a context of the older format. -/
def around {d : ℕ} (E : TupleContext A d) (j : ℕ) : List A :=
  if j = 0 then E.left.toList
  else if h : j - 1 < d - 1 then (E.gaps ⟨j-1, h⟩).val.toList else E.right.toList

theorem fill_around {d : ℕ} (hd : 0 < d) (E : TupleContext A d) (x : Tuple A d) :
    (E.fill x).toList =
      General.fill ((List.range (d+1)).map (around E)) (List.ofFn fun i => (x i).val.toList) := by
  refine fill_context hd E x _ (by simp [around]) (fun i => ?_) ?_
  · have := i.isLt
    simp [around]
  · simp [around, hd.ne']

theorem around_context {d : ℕ} (E : TupleContext A d) :
    IsContext d ((List.range (d+1)).map (around E)) := by
  refine ⟨by simp, ?_⟩
  intro u hu
  rw [← List.map_tail, ← List.map_dropLast] at hu
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hj
  simp only [List.getElem_dropLast, List.getElem_tail, List.getElem_range]
  have hn' : n < d - 1 := by simpa using hn
  simp only [around, Nat.add_eq_zero, one_ne_zero, and_false, if_false, Nat.add_sub_cancel, hn',
    dif_pos]
  exact fun e => (E.gaps ⟨n, hn'⟩).property (FreeMonoid.toList.injective e)

theorem ofFn_pos {d : ℕ} (x : Tuple A d) : Pos (List.ofFn fun i => (x i).val.toList) := by
  intro u hu
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  exact fun e => (x i).property (FreeMonoid.toList.injective e)

theorem ofFn_type {d : ℕ} (x : Tuple A d) :
    ty s (List.ofFn fun i => (x i).val.toList) = List.ofFn fun i => ((type s x i : S) : WithOne S) := by
  simp only [ty, typ, List.map_ofFn]
  congr 1
  funext i
  exact ofHom_pos s (x i).property

/-- The printed class is the one used in all earlier modules. -/
theorem sub_iff {d : ℕ} (hd : 0 < d) : L ∈ Sub s d ↔ SubAt s (words L) d := by
  constructor
  · rintro h x y ht ⟨E, h1, h2⟩
    have h1' : (E.fill x).toList ∈ L := h1
    have h2' : (E.fill y).toList ∈ L := h2
    rw [fill_around hd] at h1' h2'
    have := equiv_iff.mp (h _ _ (by simp) (by simp) (ofFn_pos x) (ofFn_pos y)
      (by rw [ofFn_type, ofFn_type, ht]) ⟨_, around_context E, h1', h2'⟩)
    refine ⟨ht, Set.ext fun F => ?_⟩
    change (F.fill x).toList ∈ L ↔ (F.fill y).toList ∈ L
    rw [fill_around hd, fill_around hd]
    exact this.2 _ (by simp) (around_context F).2
  · exact fun h => sub_iff_subD.mpr (subD_of_subAt hd h)

theorem promise_iff {h : ℕ} : L ∈ Promise s h ↔ SubUpTo s (words L) h :=
  ⟨fun H d h0 hd => (sub_iff h0).mp (H d h0 hd), fun H d h0 hd => (sub_iff h0).mpr (H d h0 hd)⟩

theorem promise_subD {h : ℕ} (H : L ∈ Promise s h) : ∀ d, 0 < d → d ≤ h → SubD (ofHom s) L d :=
  fun d h0 hd => sub_iff_subD.mp (H d h0 hd)

/-- Two tuples of nonempty words of equal type that share a context are equivalent. -/
theorem equiv_of_shared {h : ℕ} (H : L ∈ Promise s h) {x y : Tup A} (h0 : 1 ≤ x.length)
    (hl : x.length ≤ h) (px : Pos x) (py : Pos y) (ht : ty s x = ty s y) {E : Tup A}
    (hE : IsContext x.length E) (h1 : fill E x ∈ L) (h2 : fill E y ∈ L) : Equiv s L x y :=
  H _ h0 hl x y rfl (typ_len ht).symm px py ht ⟨E, hE, h1, h2⟩

/-! ### The remarks after the definition -/

theorem isContext_one (u v : List A) : IsContext 1 [u, v] := ⟨rfl, by intro x hx; simp at hx⟩

theorem fill_word (u v x : List A) : fill [u, v] [x] = u ++ x ++ v := rfl

theorem context_one {E : Tup A} (h : E.length = 2) : ∃ u v, E = [u, v] := List.length_eq_two.mp h

/-- On words the equivalence is equality of types and of the usual distributions. -/
theorem word_equiv {x y : List A} : Equiv s L [x] [y] ↔
    (ofHom s).ty x = (ofHom s).ty y ∧ ∀ u v, u ++ x ++ v ∈ L ↔ u ++ y ++ v ∈ L := by
  rw [equiv_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [typ] using h1, fun u v => h2 [u, v] rfl (isContext_one u v).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [typ] using h1, fun D hD _ => ?_⟩
    obtain ⟨u, v, rfl⟩ := context_one hD
    exact h2 u v

/-- It is a congruence on Σ*. -/
theorem word_congruence {x y x' y' : List A} (h : Equiv s L [x] [y]) (h' : Equiv s L [x'] [y']) :
    Equiv s L [x ++ x'] [y ++ y'] := by
  rw [word_equiv] at h h' ⊢
  refine ⟨by rw [(ofHom s).app, (ofHom s).app, h.1, h'.1], fun u v => ?_⟩
  have h1 := h.2 u (x' ++ v)
  have h2 := h'.2 (u ++ y) v
  simp only [List.append_assoc] at h1 h2 ⊢
  exact h1.trans h2

/-- The empty word forms a class by itself. -/
theorem empty_class {x : List A} (h : Equiv s L [x] [[]]) : x = [] := by
  have := (word_equiv.mp h).1
  rw [(ofHom s).nil] at this
  exact (ofHom s).one x this

/-- An empty component can turn a condition with two holes into one with one hole. -/
theorem fill_empty_component (v₀ v₁ v₂ x : List A) :
    fill [v₀, v₁, v₂] [x, []] = fill [v₀, v₁ ++ v₂] [x] := by simp [fill]

theorem fill_ne {x : Tup A} (h0 : 1 ≤ x.length) (px : Pos x) {E : Tup A}
    (hE : E.length = x.length + 1) : fill E x ≠ [] := by
  cases x with
  | nil => simp at h0
  | cons u x => cases E with
    | nil => simp at hE
    | cons v E => simp [fill, px u (by simp)]

/-- Adding or removing the empty word does not affect the conditions (c) and (d). -/
theorem sub_away {M : Set (List A)} (hM : ∀ w, w ≠ [] → (w ∈ L ↔ w ∈ M)) {d : ℕ} (hd : 1 ≤ d) :
    L ∈ Sub s d ↔ M ∈ Sub s d := by
  have key : ∀ {L M : Set (List A)}, (∀ w, w ≠ [] → (w ∈ L ↔ w ∈ M)) → L ∈ Sub s d → M ∈ Sub s d := by
    rintro L M hM h x y hx hy px py ht ⟨E, hE, h1, h2⟩
    have fx : ∀ D : Tup A, D.length = d+1 → (fill D x ∈ L ↔ fill D x ∈ M) := fun D hD =>
      hM _ (fill_ne (by omega) px (by rw [hx]; exact hD))
    have fy : ∀ D : Tup A, D.length = d+1 → (fill D y ∈ L ↔ fill D y ∈ M) := fun D hD =>
      hM _ (fill_ne (by omega) py (by rw [hy]; exact hD))
    have := equiv_iff.mp (h x y hx hy px py ht ⟨E, hE, (fx E hE.1).mpr h1, (fy E hE.1).mpr h2⟩)
    refine equiv_iff.mpr ⟨ht, fun D hD iD => ?_⟩
    have hD' : D.length = d+1 := by rw [← hx]; exact hD
    exact (fx D hD').symm.trans ((this.2 D hD iD).trans (fy D hD'))
  exact ⟨key hM, key fun w hw => (hM w hw).symm⟩

theorem promise_with_empty {h : ℕ} : L ∪ {[]} ∈ Promise s h ↔ L ∈ Promise s h :=
  forall_congr' fun _ => forall_congr' fun h1 => forall_congr' fun _ =>
    sub_away (fun w hw => by simp [hw]) h1

theorem promise_without_empty {h : ℕ} : L \ {[]} ∈ Promise s h ↔ L ∈ Promise s h :=
  forall_congr' fun _ => forall_congr' fun h1 => forall_congr' fun _ =>
    sub_away (fun w hw => by simp [hw]) h1

end P13.Printed
