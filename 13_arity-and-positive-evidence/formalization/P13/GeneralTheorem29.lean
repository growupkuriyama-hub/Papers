import P13.GeneralCompletion
import P13.UniformReduction
import P13.FactorialPower
import P13.TupleContext
import P13.GeneralThickness

/-! Theorem 2.9 with at least two holes as printed: arbitrary MCFGs of fan-out at
most f and any rank, with the size, the rule thickness and the substitutability
condition of the manuscript. -/
namespace P13.General

open Finset P11.FixedTyping P13.TupleContext

variable {A S : Type*} [Semigroup S]

/-- The typing of the manuscript, with an identity for the empty word. -/
noncomputable def ofHom (s : PosWord A →ₙ* S) : Typing A (WithOne S) where
  ty w := extendTyping s (FreeMonoid.ofList w)
  nil := map_one _
  app u v := map_mul (extendTyping s) (FreeMonoid.ofList u) (FreeMonoid.ofList v)
  one u h := by
    by_contra hu
    have hu' : (FreeMonoid.ofList u : Word A) ≠ 1 := fun e => hu (FreeMonoid.ofList.injective e)
    exact WithOne.coe_ne_one ((extendTyping_pos s ⟨_, hu'⟩).symm.trans h)

/-- A language of lists as a set of words. -/
def words (L : Set (List A)) : Set (Word A) := {w | w.toList ∈ L}

local instance [Fintype S] : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

theorem ofHom_pos (s : PosWord A →ₙ* S) {u : List A} (hu : (FreeMonoid.ofList u : Word A) ≠ 1) :
    (ofHom s).ty u = (s ⟨FreeMonoid.ofList u, hu⟩ : WithOne S) := extendTyping_pos s ⟨_, hu⟩

theorem fill_ofFn : ∀ (d : ℕ) (x : Fin d → List A) (v : ℕ → List A),
    fill ((List.range (d+1)).map v) (List.ofFn x) =
      v 0 ++ (List.ofFn fun i : Fin d => x i ++ (if i.val < d-1 then v (i.val+1) else [])).flatten ++
        if d = 0 then [] else v d
  | 0, x, v => by simp [fill, List.range_succ]
  | d+1, x, v => by
    have ih := fill_ofFn d (fun i => x i.succ) (fun j => v (j+1))
    have e : (List.range (d+1+1)).map v = v 0 :: (List.range (d+1)).map fun j => v (j+1) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [e, List.ofFn_succ, fill, ih, List.ofFn_succ]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have h1 : ∀ i : Fin d, (i.val + 1 < d) = (i.val < d - 1) := fun i => by
        rw [eq_iff_iff]; omega
      simp [hd, hd.ne', h1]

theorem fill_context {d : ℕ} (hd : 0 < d) (E : TupleContext A d) (x : Tuple A d) (v : ℕ → List A)
    (h0 : v 0 = E.left.toList) (h1 : ∀ i : Fin (d-1), v (i.val+1) = (E.gaps i).val.toList)
    (h2 : v d = E.right.toList) :
    (E.fill x).toList =
      General.fill ((List.range (d+1)).map v) (List.ofFn fun i => (x i).val.toList) := by
  rw [fill_ofFn, if_neg hd.ne', h0, h2]
  simp only [TupleContext.fill, FreeMonoid.toList_mul, FreeMonoid.toList_prod, List.map_ofFn]
  congr 3
  congr 1
  funext i
  by_cases hi : i.val < d-1
  · simp [hi, h1 ⟨i.val, hi⟩]
  · simp [hi]

/-- The substitutability condition of the manuscript implies the one for lists. -/
theorem subD_of_subAt {s : PosWord A →ₙ* S} {L : Set (List A)} {d : ℕ} (hd : 0 < d)
    (h : SubAt s (words L) d) : SubD (ofHom s) L d := by
  intro x y hx hxy v w hv hw iv iw a1 a2 a3
  have hy : y.length = d := by rw [← hxy.length_eq, hx]
  have hpos : ∀ {z : Tup A}, (∀ u ∈ z, u ≠ []) → ∀ (hz : z.length = d) (i : Fin d),
      (FreeMonoid.ofList (z[i.val]'(by omega)) : Word A) ≠ 1 := by
    intro z hzn hz i e
    exact hzn _ (List.getElem_mem _) (FreeMonoid.ofList.injective e)
  have hxn : ∀ u ∈ x, u ≠ [] := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ((List.forall₂_iff_get.mp hxy).2 i hi (by omega)).1
  have hyn : ∀ u ∈ y, u ≠ [] := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ((List.forall₂_iff_get.mp hxy).2 i (by omega) hi).2.1
  let X : Tuple A d := fun i => ⟨_, hpos hxn hx i⟩
  let Y : Tuple A d := fun i => ⟨_, hpos hyn hy i⟩
  have hT : type s X = type s Y := by
    funext i
    have := ((List.forall₂_iff_get.mp hxy).2 i (by omega) (by omega)).2.2
    exact WithOne.coe_inj.mp ((ofHom_pos s (hpos hxn hx i)).symm.trans
      (this.trans (ofHom_pos s (hpos hyn hy i))))
  have ctx : ∀ v : Tup A, v.length = d+1 → Inner v → ∃ E : TupleContext A d,
      ∀ z : Tup A, ∀ (hz : z.length = d) (hzn : ∀ u ∈ z, u ≠ []),
        (E.fill fun i => ⟨_, hpos hzn hz i⟩).toList = General.fill v z := by
    intro v hv iv
    have hg : ∀ i : Fin (d-1), (FreeMonoid.ofList (comp v (i.val+1)) : Word A) ≠ 1 := by
      intro i e
      have e : comp v (i.val+1) = [] := FreeMonoid.ofList.injective e
      refine iv (comp v (i.val+1)) ?_ e
      have hl : i.val < v.tail.dropLast.length := by simp [hv]
      have : v.tail.dropLast[i.val] = comp v (i.val+1) := by
        simp [comp, List.getElem?_eq_getElem (show i.val+1 < v.length by omega)]
      rw [← this]; exact List.getElem_mem _
    refine ⟨⟨FreeMonoid.ofList (comp v 0), fun i => ⟨_, hg i⟩, FreeMonoid.ofList (comp v d)⟩, ?_⟩
    intro z hz hzn
    rw [fill_context hd _ _ (comp v) rfl (fun _ => rfl) rfl, ← hv, comp_range]
    congr 1
    apply List.ext_getElem (by simp [hz])
    intro n _ _
    simp
  obtain ⟨E, hE⟩ := ctx v hv iv
  obtain ⟨F, hF⟩ := ctx w hw iw
  have := rectangle h hT (E := E) (F := F)
    (show (E.fill X).toList ∈ L by rw [hE x hx hxn]; exact a1)
    (show (E.fill Y).toList ∈ L by rw [hE y hy hyn]; exact a2)
    (show (F.fill X).toList ∈ L by rw [hF x hx hxn]; exact a3)
  have h4 : (F.fill Y).toList ∈ L := this
  rwa [hF y hy hyn] at h4

theorem toList_pow (w : Word A) (n : ℕ) : (w^n).toList = rep w.toList n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', FreeMonoid.toList_mul, ih, rep_succ]

theorem product_toList (ps : List (Scan.Piece A)) :
    (Scan.product ps).toList = (ps.map fun p => rep p.1.toList p.2).flatten := by
  simp only [Scan.product, FreeMonoid.toList_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => toList_pow p.1 p.2

/-- Theorem 5.1 supplies the reduction. -/
theorem exists_nform [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (s : PosWord A →ₙ* S) :
    ∃ c b B k : ℕ, ∀ L : Set (List A), SubTwo (words L) s →
      Nonempty (NForm (ofHom s) L c b fun U => B*(U+1)^k) := by
  classical
  let c := blockLength A S
  let k := Fintype.card A^c
  refine ⟨c, 3*k+1, Nat.card (Collect.Skeleton A c k), k, fun L hL => ?_⟩
  have hs := fun w : Word A => Collect.normalize_sound s w
  have hp := fun w : Word A => Collect.normalize_one_power s w
  refine ⟨⟨fun u => (Collect.normalize s (FreeMonoid.ofList u)).toList, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u a b
    exact (hs (FreeMonoid.ofList u)).dist (words L) hL (FreeMonoid.ofList a) (FreeMonoid.ofList b)
  · intro u; exact (hs (FreeMonoid.ofList u)).length_eq.symm
  · intro u; exact (hs (FreeMonoid.ofList u)).type_eq.symm
  · intro u
    obtain ⟨ps, h1, h2, h3⟩ := Collect.one_power_bounded (hp (FreeMonoid.ofList u))
    refine ⟨nz (ps.map fun p => rep p.1.toList p.2), ?_, ?_, ?_⟩
    · exact (List.length_filter_le _ _).trans (by simpa using h1)
    · rw [nz_flatten, ← product_toList, h3]
    · intro x hx
      obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ⟨by simpa using hne, p.1.toList, p.2, rfl, h2 p hp⟩
  · intro U
    refine le_trans (Set.ncard_le_ncard ?_ ?_) (Collect.one_power_card (A := A) c k U)
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨(hs (FreeMonoid.ofList u)).length_eq.symm.le.trans hu, hp _⟩
    · exact (List.finite_length_le A U).subset fun w hw => hw.1

/-! ### Polynomial bounds -/

def PolyB (F : ℕ → ℕ) : Prop := ∃ c d, ∀ x, F x ≤ c*(x+1)^d

theorem PolyB.const (a : ℕ) : PolyB fun _ => a := ⟨a, 0, fun _ => by simp⟩

theorem PolyB.id : PolyB fun x => x := ⟨1, 1, fun x => by simp⟩

theorem PolyB.add {F H : ℕ → ℕ} (h : PolyB F) (h' : PolyB H) : PolyB fun x => F x + H x := by
  obtain ⟨c, d, h⟩ := h
  obtain ⟨c', d', h'⟩ := h'
  refine ⟨c+c', d+d', fun x => ?_⟩
  have h1 : (x+1)^d ≤ (x+1)^(d+d') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (x+1)^d' ≤ (x+1)^(d+d') := Nat.pow_le_pow_right (by omega) (by omega)
  calc _ ≤ c*(x+1)^d + c'*(x+1)^d' := Nat.add_le_add (h x) (h' x)
    _ ≤ c*(x+1)^(d+d') + c'*(x+1)^(d+d') :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = _ := by ring

theorem PolyB.mul {F H : ℕ → ℕ} (h : PolyB F) (h' : PolyB H) : PolyB fun x => F x * H x := by
  obtain ⟨c, d, h⟩ := h
  obtain ⟨c', d', h'⟩ := h'
  exact ⟨c*c', d+d', fun x => (Nat.mul_le_mul (h x) (h' x)).trans (by rw [pow_add]; apply le_of_eq; ring)⟩

theorem PolyB.pow {F : ℕ → ℕ} (h : PolyB F) (n : ℕ) : PolyB fun x => F x ^ n := by
  induction n with
  | zero => simpa using PolyB.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem poly_bound (b θ f Δ B k : ℕ) : ∃ c d, ∀ ν m t r x : ℕ, ν ≤ x → m ≤ x → t ≤ x →
    r ≤ x →
    let H := heightB ν θ f m
    let U := subB (fun U => B*(U+1)^k) Δ f t r H
    m*(b+1)*(H*(t+r*U)) + U ≤ c*(x+1)^d := by
  have hH : PolyB fun x => heightB x θ f x := by
    unfold heightB
    exact .mul .id (.pow (.add (.pow (.mul (.add .id (.const _)) (.const _)) 2) (.const _)) f)
  have hU : PolyB fun x => subB (fun U => B*(U+1)^k) Δ f x x (heightB x θ f x) := by
    unfold subB
    exact .mul .id (.pow (.pow (.mul (.const _) (.pow (.add
      (.add (.mul hH .id) (.mul (.const _) (.add (.mul (.const _) (.mul .id hH)) (.const _))))
        (.const _)) k)) 2) f)
  obtain ⟨c, d, hcd⟩ : PolyB fun x => x*(b+1)*(heightB x θ f x *
      (x + x*subB (fun U => B*(U+1)^k) Δ f x x (heightB x θ f x))) +
        subB (fun U => B*(U+1)^k) Δ f x x (heightB x θ f x) :=
    .add (.mul (.mul .id (.const _)) (.mul hH (.add .id (.mul .id hU)))) hU
  refine ⟨c, d, fun ν m t r x h1 h2 h3 h5 => ?_⟩
  intro H U
  have e1 : H ≤ heightB x θ f x := by
    simp only [H, heightB]
    gcongr
  have e2 : U ≤ subB (fun U => B*(U+1)^k) Δ f x x (heightB x θ f x) := by
    simp only [U, subB]
    gcongr
  have hx := hcd x
  beta_reduce at hx
  refine le_trans ?_ hx
  gcongr

/-! ### The theorem -/

/-- A word fits a typed partial word, Definition 2.8(b). -/
def PFits (s : PosWord A →ₙ* S) : List (A ⊕ S) → List A → Prop
  | [], w => w = []
  | Sum.inl a :: Q, w => ∃ v, w = a :: v ∧ PFits s Q v
  | Sum.inr t :: Q, w => ∃ (u : PosWord A) (v : List A), w = u.val.toList ++ v ∧ s u = t ∧ PFits s Q v

theorem pfits_iff (s : PosWord A →ₙ* S) : ∀ (Q : List (A ⊕ S)) (w : List A),
    PFits s Q w ↔ Fits (ofHom s) (Q.map (Sum.map id ((↑) : S → WithOne S))) w
  | [], _ => Iff.rfl
  | Sum.inl a :: Q, w => by
    simp only [PFits, List.map_cons, Sum.map_inl, Fits, pfits_iff s Q, id]
  | Sum.inr t :: Q, w => by
    simp only [PFits, List.map_cons, Sum.map_inr, Fits, pfits_iff s Q]
    constructor
    · rintro ⟨u, v, rfl, rfl, hv⟩
      exact ⟨_, v, rfl, extendTyping_pos s u, hv⟩
    · rintro ⟨u, v, rfl, hu, hv⟩
      have hne : (FreeMonoid.ofList u : Word A) ≠ 1 := by
        intro e
        have : u = [] := FreeMonoid.ofList.injective e
        rw [this, (ofHom s).nil] at hu
        exact WithOne.one_ne_coe hu
      exact ⟨⟨_, hne⟩, v, rfl, WithOne.coe_inj.mp ((ofHom_pos s hne).symm.trans hu), hv⟩

/-- Theorem 2.9 for at least two holes, for arbitrary MCFGs: components may be empty,
rules need not be good, and the rank is not bounded. -/
theorem short_completions [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (s : PosWord A →ₙ* S) {f h : ℕ} (hfh : f ≤ h) (h2 : 2 ≤ h) :
    ∃ c d : ℕ, ∀ {N : Type*} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Trim G → (∀ x, x ∈ G.rules ↔ x ∈ P) → (∀ X, G.fan X ≤ f) → ThickLE G t →
      SubUpTo s (words (lang G)) h → ∀ Q : List (A ⊕ S), (∃ w ∈ lang G, PFits s Q w) →
        ∃ w ∈ lang G, PFits s Q w ∧ w.length ≤ c*(size P + t + Q.length + 1)^d := by
  classical
  obtain ⟨c₀, b, B, k, hR⟩ := exists_nform s
  let M := (Fintype.card S).factorial
  obtain ⟨c, d, hcd⟩ := poly_bound b (Fintype.card (WithOne S)) f ((c₀+1)*M) B k
  refine ⟨c, d, ?_⟩
  intro N _ G P t hG hP hF hT hSub Q hQ
  obtain ⟨R⟩ := hR (lang G) ((subAt_two_iff s _).mp (hSub 2 (by omega) h2))
  have hone : ∀ X r, (X, r) ∈ G.rules → 1 + r.rank + r.body.flatten.length ≤ size P := by
    intro X r hr
    have := Finset.single_le_sum (f := fun x : N × Rule A N => 1 + x.2.rank + x.2.body.flatten.length)
      (fun _ _ => Nat.zero_le _) ((hP (X, r)).mp hr)
    exact this.trans (Nat.le_add_left _ _)
  have hM : ∀ x : WithOne S, x^M * x^M = x^M := by
    intro x
    induction x using WithOne.recOneCoe with
    | one => simp
    | coe x => exact Observation.factorial_idempotent x
  have hones : NoOnes (Q.map (Sum.map id ((↑) : S → WithOne S))) := by
    intro t ht
    obtain ⟨q, _, hq⟩ := List.mem_map.mp ht
    rcases q with a | e
    · simp at hq
    · simp only [Sum.map_inr, Sum.inr.injEq] at hq
      rw [← hq]; exact WithOne.coe_ne_one
  have hs1 : 1 ≤ size P := by
    have : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨G.start⟩
    unfold size; omega
  obtain ⟨w, w1, w2, w3⟩ := completion_bound hG hT (r := size P) hs1
    (fun X r hr => by have := hone X r hr; omega) hF hfh h2
    (fun j h0 hj => subD_of_subAt h0 (hSub j h0 hj)) R
    (Nat.factorial_pos _) hM (Q.map (Sum.map id ((↑) : S → WithOne S))) hones
    (by obtain ⟨w, h1, h2⟩ := hQ; exact ⟨w, h1, (pfits_iff s Q w).mp h2⟩)
  refine ⟨w, w1, (pfits_iff s Q w).mpr w2, w3.trans ?_⟩
  rw [List.length_map]
  exact hcd (Fintype.card N) Q.length t (size P) (size P + t + Q.length)
    (by unfold size; omega) (by omega) (by omega) (by omega)

/-- Drop the slots that ask for the empty word. -/
def dropOnes : List (A ⊕ WithOne S) → List (A ⊕ S)
  | [] => []
  | Sum.inl a :: Q => Sum.inl a :: dropOnes Q
  | Sum.inr none :: Q => dropOnes Q
  | Sum.inr (some t) :: Q => Sum.inr t :: dropOnes Q

theorem fits_dropOnes (s : PosWord A →ₙ* S) : ∀ (Q : List (A ⊕ WithOne S)) (w : List A),
    Fits (ofHom s) Q w ↔ PFits s (dropOnes Q) w
  | [], _ => Iff.rfl
  | Sum.inl a :: Q, w => by simp only [Fits, dropOnes, PFits, fits_dropOnes s Q]
  | Sum.inr none :: Q, w => by
    simp only [Fits, dropOnes, ← fits_dropOnes s Q]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      have : u = [] := (ofHom s).one u hu
      rw [this]; exact hv
    · intro hw
      exact ⟨[], w, rfl, (ofHom s).nil, hw⟩
  | Sum.inr (some t) :: Q, w => by
    simp only [Fits, dropOnes, PFits, ← fits_dropOnes s Q]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      have hne : u ≠ [] := by
        rintro rfl
        rw [(ofHom s).nil] at hu
        exact WithOne.one_ne_coe hu
      exact ⟨⟨_, fun e => hne (FreeMonoid.ofList.injective e)⟩, v, rfl,
        WithOne.coe_inj.mp ((ofHom_pos s (fun e => hne (FreeMonoid.ofList.injective e))).symm.trans hu), hv⟩
    · rintro ⟨u, v, rfl, rfl, hv⟩
      exact ⟨_, v, rfl, extendTyping_pos s u, hv⟩

omit [Semigroup S] in
theorem dropOnes_length (Q : List (A ⊕ WithOne S)) : (dropOnes Q).length ≤ Q.length := by
  induction Q with
  | nil => exact le_rfl
  | cons q Q ih => rcases q with a | (_ | t) <;> simp only [dropOnes, List.length_cons] <;> omega

/-- The same bound for partial words over the types with an identity. -/
theorem short_completions_ext [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (s : PosWord A →ₙ* S) {f h : ℕ} (hfh : f ≤ h) (h2 : 2 ≤ h) :
    ∃ c d : ℕ, ∀ {N : Type*} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Trim G → (∀ x, x ∈ G.rules ↔ x ∈ P) → (∀ X, G.fan X ≤ f) → ThickLE G t →
      SubUpTo s (words (lang G)) h → ∀ Q : List (A ⊕ WithOne S),
        (∃ w ∈ lang G, Fits (ofHom s) Q w) →
        ∃ w ∈ lang G, Fits (ofHom s) Q w ∧ w.length ≤ c*(size P + t + Q.length + 1)^d := by
  obtain ⟨c, d, h⟩ := short_completions s hfh h2
  refine ⟨c, d, ?_⟩
  intro N _ G P t hG hP hF hT hSub Q ⟨w, h1, h2⟩
  obtain ⟨v, v1, v2, v3⟩ := h G P t hG hP hF hT hSub (dropOnes Q)
    ⟨w, h1, (fits_dropOnes s Q w).mp h2⟩
  refine ⟨v, v1, (fits_dropOnes s Q v).mpr v2, v3.trans ?_⟩
  have := dropOnes_length Q
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end P13.General
