import P13.GeneralOperator
import P13.GeneralSurround
import P13.PrintedEnlargedEvidence
import P13.MainEvidenceStatements

/-! Propositions 3.5, 3.7 and 3.10, Corollary 3.6 and Theorem 2.7(a) for arbitrary
MCFGs with at least two holes: components may be empty and rules need not be good. -/
namespace P13.General

open Finset P11.FixedTyping P13.TupleContext P13.MCFG.TupleLearning.NativeLearner
open P13.NativeUnrestrictedOperator P13.MainEvidence

variable {A S : Type} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]

/-- The hypotheses on a presentation in Theorems 2.7 and 2.9. -/
structure Presents {N : Type*} [Fintype N] (s : PosWord A →ₙ* S) (f h : ℕ) (G : Grammar A N)
    (P : Finset (N × Rule A N)) (t : ℕ) : Prop where
  trim : Trim G
  table : ∀ x, x ∈ G.rules ↔ x ∈ P
  fan : ∀ X, G.fan X ≤ f
  thick : ThickLE G t
  sub : SubUpTo s (words (lang G)) h

universe u

/-- Theorem 2.9 for partial words in which a slot may also ask for the empty word. -/
def ShortCompletions (s : PosWord A →ₙ* S) (f h : ℕ) : Prop :=
  ∃ c d : ℕ, ∀ {N : Type u} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
    Presents s f h G P t → ∀ Q : List (A ⊕ WithOne S), (∃ w ∈ lang G, Fits (ofHom s) Q w) →
      ∃ w ∈ lang G, Fits (ofHom s) Q w ∧ w.length ≤ c*(size P + t + Q.length + 1)^d

theorem two_hole_completions (s : PosWord A →ₙ* S) {f h : ℕ} (hfh : f ≤ h) (h2 : 2 ≤ h) :
    ShortCompletions.{u} s f h := by
  obtain ⟨c, d, hB⟩ := short_completions_ext s hfh h2
  exact ⟨c, d, fun G P t hP => hB G P t hP.trim hP.table hP.fan hP.thick hP.sub⟩

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
/-- Corollary 3.6: names of polynomial length. -/
theorem names_exist (s : PosWord A →ₙ* S) {f h : ℕ} (hfh : f ≤ h)
    (hSC : ShortCompletions.{u} s f h) :
    ∃ ℓ : ℕ → ℕ, PolyB ℓ ∧ ∀ {N : Type u} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N))
      (t : ℕ), Presents s f h G P t → Nonempty (Names G (ofHom s) (ℓ (size P + t))) := by
  classical
  obtain ⟨c, d, hB⟩ := hSC
  let C : ℕ → ℕ := fun x => x*2^(f+1)*(x+(f+1)*(x*2^(f+1))*x)
  let ℓ₁ : ℕ → ℕ := fun x => c*(x+(C x+2*f)+1)^d+f
  let ℓ : ℕ → ℕ := fun x => ℓ₁ x + c*(x+(ℓ₁ x+f+1)+1)^d
  have pC : PolyB C := .mul (.mul .id (.const _)) (.add .id (.mul (.mul (.const _)
    (.mul .id (.const _))) .id))
  have p1 : PolyB ℓ₁ := .add (.mul (.const _) (.pow (.add (.add .id (.add pC (.const _)))
    (.const _)) d)) (.const _)
  have pl : PolyB ℓ := .add p1 (.mul (.const _) (.pow (.add (.add .id (.add (.add p1 (.const _))
    (.const _))) (.const _)) d))
  refine ⟨ℓ, pl, ?_⟩
  intro N _ G P t hP
  set x := size P + t with hx
  have hSD : ∀ k, 0 < k → k ≤ h → SubD (ofHom s) (lang G) k := fun k h0 hk =>
    subD_of_subAt h0 (hP.sub k h0 hk)
  let B : ℕ → ℕ := fun q => c*(x+q+1)^d
  have hC : Completes (ofHom s) (lang G) B :=
    ⟨fun a b hab => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _),
      fun Q hQ => hB G P t hP Q hQ⟩
  have hsur : ∀ X vs, Ctx G X vs → ∃ us, Ctx G X us ∧ total us ≤ C x := by
    intro X vs hv
    obtain ⟨us, u1, _, _, _, u2⟩ := short_surrounding hP.trim hP.fan hP.thick hv
    refine ⟨us, u1, u2.trans ?_⟩
    have hN : Fintype.card N ≤ x := by unfold size at hx; omega
    have ht : t ≤ x := by omega
    simp only [C]
    gcongr
  have hname : ∀ σ : Sort' N (WithOne S), ∃ y D : Tup A, ∀ vs z, Node G (ofHom s) σ vs z →
      Name G (ofHom s) σ (ℓ x) y D := by
    intro σ
    by_cases hσ : ∃ vs z, Node G (ofHom s) σ vs z
    · obtain ⟨vs, z, hn⟩ := hσ
      obtain ⟨y, D, hD⟩ := exists_name hC hP.fan hfh hSD hsur hn
      exact ⟨y, D, fun _ _ _ => hD⟩
    · exact ⟨[], [], fun vs z hn => (hσ ⟨vs, z, hn⟩).elim⟩
  choose nx nD hok using hname
  exact ⟨⟨nx, nD, hok⟩⟩

/-! ### Counting sorts and annotated rules -/

section Count
variable {T : Type} [Monoid T] [Fintype T] {N : Type*} [Fintype N] {τ : Typing A T}

noncomputable def sortFrom (G : Grammar A N) (f : ℕ) (x : N × (Fin (f+1) → Bool) × (Fin f → T)) :
    Sort' N T :=
  (x.1, (List.range (G.fan x.1+1)).map (fun j => if h : j < f+1 then x.2.1 ⟨j, h⟩ else false),
    (List.range (G.fan x.1)).map (fun j => if h : j < f then x.2.2 ⟨j, h⟩ else 1))

theorem list_from {α : Type*} (l : List α) (F : ℕ) (hl : l.length ≤ F) (d : α) :
    l = (List.range l.length).map fun j => if h : j < F then
      (fun i : Fin F => (l[i.val]?).getD d) ⟨j, h⟩ else d := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [show n < F by omega, List.getElem?_eq_getElem h1]

omit [Fintype A] [DecidableEq A] [Fintype T] [Fintype N] in
theorem sortFrom_surj {G : Grammar A N} {f : ℕ} (hF : ∀ X, G.fan X ≤ f) {σ : Sort' N T}
    {vs y : Tup A} (h : Node G τ σ vs y) : ∃ x, sortFrom G f x = σ := by
  obtain ⟨X, m, ts⟩ := σ
  have h1 : m.length = G.fan X + 1 := by
    have hm : mask vs = m := h.msk
    rw [← hm]; simpa [mask] using h.ctx.length
  have h2 : ts.length = G.fan X := by
    have hm : typ τ y = ts := h.ty
    rw [← hm]; simpa [typ] using h.der.length
  have hX := hF X
  refine ⟨(X, fun i => (m[i.val]?).getD false, fun i => (ts[i.val]?).getD 1), ?_⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have := list_from m (f+1) (by omega) false
    rw [h1] at this; exact this.symm
  · have := list_from ts f (by omega) 1
    rw [h2] at this; exact this.symm

noncomputable def keyFrom (G : Grammar A N) (f r : ℕ)
    (x : (N × Rule A N) × (Fin (f+1) → Bool) × (Fin r → Fin f → T)) : Key A N T :=
  (x.1.1, x.1.2, (List.range (G.fan x.1.1+1)).map
      (fun j => if h : j < f+1 then x.2.1 ⟨j, h⟩ else false),
    (List.range x.1.2.rank).map fun i => (List.range (G.fan (x.1.2.child i))).map fun j =>
      if hi : i < r then (if hj : j < f then x.2.2 ⟨i, hi⟩ ⟨j, hj⟩ else 1) else 1)

omit [Fintype A] [DecidableEq A] [Fintype T] [Fintype N] in
theorem keyFrom_surj {G : Grammar A N} {f r : ℕ} (hF : ∀ X, G.fan X ≤ f)
    (hr : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r) {κ : Key A N T} {vs : Tup A} {ys : ℕ → Tup A}
    (h : RNode G τ κ vs ys) : ∃ x, x.1 = (κ.1, κ.2.1) ∧ keyFrom G f r x = κ := by
  obtain ⟨X, ρ, m, ts⟩ := κ
  have h1 : m.length = G.fan X + 1 := by
    have hm : mask vs = m := h.msk
    rw [← hm]; simpa [mask] using h.ctx.length
  have hX := hF X
  have hρ : ρ.rank ≤ r := hr _ _ h.rule
  refine ⟨((X, ρ), fun i => (m[i.val]?).getD false,
    fun i j => ((typ τ (ys i.val))[j.val]?).getD 1), rfl, ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · have := list_from m (f+1) (by omega) false
    rw [h1] at this; exact this.symm
  · refine Eq.trans ?_ h.ty
    refine List.map_congr_left fun i hi => ?_
    have hi : i < ρ.rank := List.mem_range.mp hi
    have hl : (typ τ (ys i)).length = G.fan (ρ.child i) := by
      simpa [typ] using (h.kids i hi).length
    have := list_from (typ τ (ys i)) f (by rw [hl]; exact hF _) 1
    rw [hl] at this
    refine Eq.trans ?_ this.symm
    simp [show i < r by omega]

open Classical in
/-- The sample of Proposition 3.5. -/
noncomputable def sample {G : Grammar A N} {ℓ : ℕ} (P : Names G τ ℓ) (R : Finset (N × Rule A N))
    (f r : ℕ) : Finset (List A) :=
  ((univ.filter fun x => ∃ vs y, Node G τ (sortFrom G f x) vs y).image
      fun x => nameWord P (sortFrom G f x)) ∪
    ((((R ×ˢ univ).filter fun x : (N × Rule A N) × (Fin (f+1) → Bool) × (Fin r → Fin f → T) =>
        ∃ vs ys, RNode G τ (keyFrom G f r x) vs ys).image fun x => ruleWord P (keyFrom G f r x)) ∪
      if [] ∈ lang G then {[]} else ∅)

omit [Fintype A] in
theorem sample_spec {G : Grammar A N} {ℓ : ℕ} (P : Names G τ ℓ) {R : Finset (N × Rule A N)}
    (hP : ∀ x, x ∈ G.rules ↔ x ∈ R) {f r t : ℕ} (hF : ∀ X, G.fan X ≤ f)
    (hr : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r) (hT : ThickLE G t) :
    (∀ w ∈ sample P R f r, w ∈ lang G ∧ w.length ≤ t + (2+r)*ℓ) ∧
    (∀ σ vs y, Node G τ σ vs y → nameWord P σ ∈ sample P R f r) ∧
    (∀ κ vs ys, RNode G τ κ vs ys → ruleWord P κ ∈ sample P R f r) ∧
    ([] ∈ lang G → [] ∈ sample P R f r) ∧
    (sample P R f r).card ≤ Fintype.card N * (2^(f+1) * Fintype.card T^f) +
      (R.card * (2^(f+1) * (Fintype.card T^f)^r) + 1) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have e : (2+r)*ℓ = 2*ℓ + r*ℓ := by ring
    have e' : (1+r)*ℓ = ℓ + r*ℓ := by ring
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      obtain ⟨vs, y, hn⟩ := (mem_filter.mp hx).2
      exact ⟨nameWord_mem hn, (nameWord_length hn).trans (by omega)⟩
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      obtain ⟨vs, ys, hn⟩ := (mem_filter.mp hx).2
      exact ⟨ruleWord_mem hn, (ruleWord_length hn ((ruleMu_le hT hn.rule).1.trans
        (ruleMu_le hT hn.rule).2) (hr _ _ hn.rule)).trans (by omega)⟩
    · split_ifs at hw with h0
      · rw [mem_singleton.mp hw]; exact ⟨h0, by simp⟩
      · simp at hw
  · intro σ vs y hn
    obtain ⟨x, rfl⟩ := sortFrom_surj hF hn
    exact mem_union_left _ (mem_image.mpr ⟨x, by simp only [mem_filter, mem_univ, true_and]; exact ⟨vs, y, hn⟩, rfl⟩)
  · intro κ vs ys hn
    obtain ⟨x, hx, rfl⟩ := keyFrom_surj hF hr hn
    refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨x, ?_, rfl⟩))
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, mem_univ _⟩, vs, ys, hn⟩
    exact (hP _).mp hn.rule
  · intro h0
    exact mem_union_right _ (mem_union_right _ (by simp [h0]))
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ((card_union_le _ _).trans
      (Nat.add_le_add ?_ ?_)))
    · refine card_image_le.trans ((card_filter_le _ _).trans (le_of_eq ?_))
      simp [Fintype.card_prod, Fintype.card_fun]
    · refine card_image_le.trans ((card_filter_le _ _).trans (le_of_eq ?_))
      simp [card_product, Fintype.card_prod, Fintype.card_fun]
    · split_ifs <;> simp

end Count

local instance [Fintype S] : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

omit [Fintype A] [DecidableEq S] in
/-- Every word of the target is accepted by the printed tuple operator. -/
theorem printed_of_names {N : Type*} [Fintype N] {G : Grammar A N} {s : PosWord A →ₙ* S} {ℓ : ℕ}
    (P : Names G (ofHom s) ℓ) {R : Finset (N × Rule A N)} (hP : ∀ x, x ∈ G.rules ↔ x ∈ R)
    {f r t : ℕ} (hf : 0 < f) (hF : ∀ X, G.fan X ≤ f)
    (hr : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r) (hT : ThickLE G t) {K : Finset (Word A)}
    (hK : ∀ w ∈ sample P R f r, FreeMonoid.ofList w ∈ K) {w : Word A} (hw : w ∈ words (lang G)) :
    PrintedPositive hf s K r w ∨ (w = 1 ∧ (1 : Word A) ∈ K) := by
  obtain ⟨_, h1, h2, h3, _⟩ := sample_spec P hP hF hr hT
  have hw : w.toList ∈ lang G := hw
  by_cases h0 : w.toList = []
  · right
    have e : w = 1 := FreeMonoid.toList.injective h0
    exact ⟨e, hK [] (h3 (h0 ▸ hw))⟩
  · left
    obtain ⟨x, x0, xK, hm⟩ := names_generate (P := P) (f := f) hF hr (K := dataSet K)
      (fun σ vs y hn => hK _ (h1 σ vs y hn)) (fun κ vs ys hn => hK _ (h2 κ vs ys hn)) hw h0
    have px : Pos [x] := by intro u hu; rw [List.mem_singleton.mp hu]; exact x0
    have pw : Pos [w.toList] := by intro u hu; rw [List.mem_singleton.mp hu]; exact h0
    have hd := hm.printed s (MCFG.TupleLearning.root hf) px pw rfl rfl
    refine ⟨⟨FreeMonoid.ofList x, ofList_ne x0⟩, ⟨w, ofList_ne h0⟩, xK, rfl, ?_⟩
    have e : ∀ (u : List A) (hu : u ≠ []) (h1 : Pos [u]) (h2 : [u].length =
        (MCFG.TupleLearning.root hf).val+1), toTuple _ [u] h1 h2 =
          fun _ => ⟨FreeMonoid.ofList u, ofList_ne hu⟩ := by
      intro u hu h1 h2
      funext i
      have hi : i.val = 0 := by have := i.isLt; change i.val < 0+1 at this; omega
      exact Subtype.ext (by simp [toTuple, hi])
    rw [e x x0, e w.toList h0] at hd
    exact hd

omit [Fintype A] [DecidableEq A] in
theorem one_le_size {N : Type*} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) :
    1 ≤ size P := by
  have : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨G.start⟩
  unfold size; omega

omit [Fintype A] [DecidableEq A] in
theorem rank_le_size {N : Type*} [Fintype N] {G : Grammar A N} {P : Finset (N × Rule A N)}
    (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ size P := by
  intro X r hr
  have := Finset.single_le_sum (f := fun x : N × Rule A N => 1 + x.2.rank + x.2.body.flatten.length)
    (fun _ _ => Nat.zero_le _) ((hP (X, r)).mp hr)
  unfold size
  simp only at this
  omega

/-- Proposition 3.7 for arbitrary MCFGs: at a fixed rank cap a sample of O(|G|) words and
polynomial cost. -/
theorem fixed_rank_samples (s : PosWord A →ₙ* S) {f h r : ℕ} (hf : 0 < f) (hfh : f ≤ h)
    (hSC : ShortCompletions.{u} s f h) (hr1 : 1 ≤ r) :
    ∃ c₀ c d : ℕ, ∀ {N : Type u} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Presents s f h G P t → (∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r) →
      ∃ F : Finset (Word A), OperatorTexts.Characteristic (ordinaryCode hf s r) codeLanguage
          (words (lang G)) F ∧ F.card ≤ c₀ * size P ∧ cost F ≤ c*(size P + t + 1)^d := by
  classical
  obtain ⟨ℓ, hℓ, hN⟩ := names_exist s hfh hSC
  let T := WithOne S
  let c₀ := 2^(f+1) * Fintype.card T^f + 2^(f+1) * (Fintype.card T^f)^r + 1
  obtain ⟨c, d, hcd⟩ : PolyB fun x => c₀*x*(x+(2+r)*ℓ x+1) :=
    .mul (.mul (.const _) .id) (.add (.add .id (.mul (.const _) hℓ)) (.const _))
  refine ⟨c₀, c, d, ?_⟩
  intro N _ G P t hP hr
  obtain ⟨M⟩ := hN G P t hP
  obtain ⟨s1, s2, s3, s4, s5⟩ := sample_spec M hP.table hP.fan hr hP.thick
  let F : Finset (Word A) := (sample M P f r).image FreeMonoid.ofList
  have hcard : F.card ≤ c₀ * size P := by
    refine card_image_le.trans (s5.trans ?_)
    have h1 : Fintype.card N ≤ size P := by unfold size; omega
    have h2 : P.card ≤ size P := by
      have : ∑ _x ∈ P, 1 ≤ ∑ x ∈ P, (1 + x.2.rank + (x.2.body.flatten).length) :=
        Finset.sum_le_sum fun _ _ => by omega
      unfold size; simp at this ⊢; omega
    calc _ ≤ size P * (2^(f+1) * Fintype.card T^f) +
          (size P * (2^(f+1) * (Fintype.card T^f)^r) + size P) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h1)
          (Nat.add_le_add (Nat.mul_le_mul_right _ h2) (one_le_size G P))
      _ = _ := by simp only [c₀]; ring
  refine ⟨F, ⟨?_, ?_⟩, hcard, ?_⟩
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hw)
    exact (s1 u hu).1
  · intro K hFK hKL
    refine Set.Subset.antisymm ((ordinaryCode_valid hf s r hfh) K _ hP.sub hKL).2 fun w hw => ?_
    exact (ordinaryCode_correct hf s r K w).mp ((ordinary_printed_accepts_iff hf s K hr1 w).mpr
      (printed_of_names M hP.table hf hP.fan hr hP.thick
        (fun u hu => hFK (mem_image.mpr ⟨u, hu, rfl⟩)) hw))
  · have hlen : ∀ w ∈ F, w.length + 1 ≤ (size P + t) + (2+r)*ℓ (size P + t) + 1 := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
      have := (s1 u hu).2
      change u.length + 1 ≤ _
      omega
    calc cost F ≤ F.card * ((size P + t) + (2+r)*ℓ (size P + t) + 1) := by
          simpa using Finset.sum_le_card_nsmul F _ _ hlen
      _ ≤ c₀*(size P + t) * ((size P + t) + (2+r)*ℓ (size P + t) + 1) :=
        Nat.mul_le_mul_right _ (hcard.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
      _ ≤ _ := hcd _

/-- Proposition 3.10 for arbitrary MCFGs of any rank. The operator is fixed before the
target, and the sample lies in the bounded language of Theorem 5.1. -/
theorem reduced_samples (s : PosWord A →ₙ* S) {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h) (h2 : 2 ≤ h)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) :
    ∃ c d : ℕ, ∀ {N : Type*} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Presents s f h G P t → ∃ F : Finset (Word A),
        OperatorTexts.Characteristic (uncappedCode hf s alphabet) codeLanguage (words (lang G)) F ∧
        (∀ w ∈ F, Collect.OnePowerShape (blockLength A S) (Fintype.card A^blockLength A S) w) ∧
        cost F ≤ c*(size P + t + 1)^d := by
  classical
  obtain ⟨ℓ, hℓ, hN⟩ := names_exist s hfh (two_hole_completions s hfh h2)
  let e := blockLength A S
  let k := Fintype.card A^e
  let g := Nat.card (Collect.Skeleton A e k)
  let n : ℕ → ℕ := fun x => x+(2+x)*ℓ x
  have hn : PolyB n := .add .id (.mul (.add (.const _) .id) hℓ)
  obtain ⟨c, d, hcd⟩ : PolyB fun x => g*(n x+1)^k*(n x+1) :=
    .mul (.mul (.const _) (.pow (.add hn (.const _)) k)) (.add hn (.const _))
  refine ⟨c, d, ?_⟩
  intro N _ G P t hP
  obtain ⟨M⟩ := hN G P t hP
  have hr := rank_le_size hP.table
  obtain ⟨s1, s2, s3, s4, s5⟩ := sample_spec M hP.table hP.fan hr hP.thick
  let F : Finset (Word A) := (sample M P f (size P)).image fun u =>
    Collect.normalize s (FreeMonoid.ofList u)
  have hmemF : ∀ w ∈ F, w ∈ words (lang G) ∧ w.length ≤ n (size P + t) ∧
      Collect.OnePowerShape e k w := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    have hp := Collect.normalize_sound s (FreeMonoid.ofList u)
    refine ⟨?_, ?_, Collect.normalize_one_power s _⟩
    · have := (hp.dist _ ((subAt_two_iff s _).mp (hP.sub 2 (by omega) h2))) 1 1
      simp only [one_mul, mul_one] at this
      exact this.mp (s1 u hu).1
    · rw [← hp.length_eq]
      refine ((s1 u hu).2 : u.length ≤ _).trans ?_
      have h1 : 2 + size P ≤ 2 + (size P + t) := by omega
      have := Nat.mul_le_mul_right (ℓ (size P + t)) h1
      simp only [n]; omega
  refine ⟨F, ⟨fun w hw => (hmemF w hw).1, ?_⟩, fun w hw => (hmemF w hw).2.2, ?_⟩
  · intro K hFK hKL
    refine Set.Subset.antisymm ((uncappedCode_valid hf s alphabet all hfh h2) K _ hP.sub hKL).2
      fun w hw => ?_
    rw [uncapped_language_printed]
    have hK : ∀ u ∈ sample M P f (size P),
        FreeMonoid.ofList u ∈ NativeUnrestrictedData.data s alphabet K := fun u hu =>
      (NativeUnrestrictedData.data_exact s alphabet all K _).mpr
        (Or.inr (hFK (mem_image.mpr ⟨u, hu, rfl⟩)))
    rcases printed_of_names M hP.table hf hP.fan hr hP.thick hK hw with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr h
  · have hcard : F.card ≤ g*(n (size P + t)+1)^k := by
      have hfin : {w : Word A | w.length ≤ n (size P + t) ∧ Collect.OnePowerShape e k w}.Finite :=
        (List.finite_length_le A _).subset fun w hw => hw.1
      refine le_trans ?_ (Collect.one_power_card (A := A) e k (n (size P + t)))
      rw [← Set.ncard_coe_Finset]
      exact Set.ncard_le_ncard (fun w hw => (hmemF w hw).2) hfin
    calc cost F ≤ F.card * (n (size P + t) + 1) := by
          simpa using Finset.sum_le_card_nsmul F (fun w => w.length + 1) _
            fun w hw => Nat.add_le_add_right (hmemF w hw).2.1 1
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
      _ ≤ _ := hcd _

end P13.General
