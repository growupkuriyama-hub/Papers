import P13.GeneralDense
import P13.GeneralMarked
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Finite.List

/-! Theorem 2.9 for arbitrary MCFGs and at least two holes. Components may be
empty and the rank is arbitrary. The uniform reduction of Theorem 5.1 enters
through the structure `NForm`. -/
namespace P13.General

open Finset

variable {A N T : Type*} [Monoid T]

/-- A length-preserving reduction to words with few powers. -/
structure NForm (τ : Typing A T) (L : Set (List A)) (c b : ℕ) (cnt : ℕ → ℕ) where
  nf : List A → List A
  eqv : ∀ u, WEq L u (nf u)
  len : ∀ u, (nf u).length = u.length
  typ : ∀ u, τ.ty (nf u) = τ.ty u
  pow : ∀ u, ∃ bs : List (List A), bs.length ≤ b ∧ bs.flatten = nf u ∧
    ∀ x ∈ bs, x ≠ [] ∧ ∃ w j, x = rep w j ∧ w.length ≤ c
  count : ∀ U, (nf '' {u | u.length ≤ U}).ncard ≤ cnt U

variable {τ : Typing A T} {L : Set (List A)} {G : Grammar A N}

def Coll.mono {w z : List A} {b b' m : ℕ} (c : Coll L w z b m) (h : b ≤ b') : Coll L w z b' m :=
  ⟨c.l, c.e, c.r, c.eqv, c.len, c.short.trans h, c.head, c.tail, c.fits⟩

theorem fill_factor : ∀ {vs y : Tup A}, vs.length = y.length + 1 → ∀ j, j < y.length →
    ∃ p q, p ++ comp y j ++ q = fill vs y
  | [], _, h, _, _ => by simp at h
  | _ :: _, [], _, j, hj => by simp at hj
  | v :: vs, y :: ys, h, j, hj => by
    cases j with
    | zero => exact ⟨v, fill vs ys, by simp [fill, comp]⟩
    | succ j =>
      obtain ⟨p, q, hp⟩ := fill_factor (vs := vs) (y := ys) (by simpa using h) j (by simpa using hj)
      refine ⟨v ++ y ++ p, q, ?_⟩
      have : comp (y :: ys) (j+1) = comp ys j := rfl
      rw [this, fill, ← hp]; simp

/-- The bound on a subtree whose components lie inside long powers. -/
theorem subtree_bound [Finite A] (hG : Trim G) {t V : ℕ} (hT : ThickLE G t)
    (hV : ∀ X r, (X, r) ∈ G.rules → (vars r.body.flatten).length ≤ V)
    {f h : ℕ} (hF : ∀ X, G.fan X ≤ f) (hfh : f ≤ h) (h2 : 2 ≤ h)
    (hS : ∀ k, 0 < k → k ≤ h → SubD τ (lang G) k) {c b Δ : ℕ} {cnt : ℕ → ℕ}
    (R : NForm τ (lang G) c b cnt) {n : ℕ} {X : N} {y : Tup A} (hy : DerH G n X y)
    {vs : Tup A} (hv : vs.length = G.fan X + 1)
    (hacc : ∀ z, Der G X z → fill vs z ∈ lang G) (w : ℕ → List A)
    (hw : ∀ j < G.fan X, w j ≠ [] ∧ (w j).length ≤ Δ ∧ τ.ty (w j) * τ.ty (w j) = τ.ty (w j) ∧
      FacOf (w j) (comp y j))
    (hmin : ∀ y' : ℕ → List A, (∀ j < G.fan X, τ.ty (y' j) = τ.ty (comp y j)) →
      fill vs ((List.range (G.fan X)).map y') ∈ lang G →
      total y ≤ ∑ j ∈ range (G.fan X), (y' j).length) :
    total y ≤ t + (2 * cnt (7*Δ*(n*V+1) + n*t)^2)^f * (t+1) := by
  classical
  set U := 7*Δ*(n*V+1) + n*t with hU
  set D := (2 * cnt U^2)^f with hD
  by_contra hlt
  push_neg at hlt
  have hylen := hy.der.length
  have hmu := mu_le_thick hG hT X
  have hv0 : ∀ i : Fin (D+1), mu G X + i.val*(t+1) ≤ total y := by
    intro i
    have : i.val*(t+1) ≤ D*(t+1) := Nat.mul_le_mul_right _ (by omega)
    omega
  choose z z1 z2 z3 z4 using fun i : Fin (D+1) =>
    dense hG hT hV hy (mu G X + i.val*(t+1)) (Nat.le_add_right _ _) (hv0 i)
  have hyL : fill vs y ∈ lang G := hacc y hy.der
  -- the collected forms
  have hcoll : ∀ i j, Nonempty (Coll (lang G) (w j) (comp (z i) j) U (comp y j).length) := by
    intro i j
    by_cases hj : j < G.fan X
    · obtain ⟨κ, β, e1, e2, e3⟩ := z2 i
      obtain ⟨w1, w2, w3, w4⟩ := hw j hj
      have hj' : j ∈ range y.length := mem_range.mpr (by omega)
      have k1 := (Finset.single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) hj').trans e2
      have k2 := (Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) hj').trans e3
      obtain ⟨C⟩ := coll_edit (L := lang G) w1 (e1 j) w4 fun h6 => by
        obtain ⟨a, k, q, hk, ha, hq⟩ := w4.split
        have hl : (comp y j).length = a.length + k * (w j).length + q.length := by
          rw [hk]; simp only [List.length_append, rep_length]
        have hpos : 0 < (w j).length := List.length_pos_iff.mpr w1
        have hk4 : 4 ≤ k := Nat.le_of_mul_le_mul_right (by omega : 4*(w j).length ≤ k*(w j).length) hpos
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk4
        obtain ⟨p, p', hp⟩ := fill_factor (by rw [hv, hylen]) j (by omega : j < y.length)
        refine moves_of_power (hS 2 (by omega) h2) w1 w3 (a := p ++ a) (b := rep (w j) m ++ q ++ p') ?_
        rw [← hp, hk, rep_add] at hyL
        simpa using hyL
      refine ⟨C.mono ?_⟩
      have : 7 * (w j).length * (κ j + 1) ≤ 7*Δ*(n*V+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ w2) (by omega)
      omega
    · have e1 : comp y j = [] := comp_of_ge (by omega)
      have e2 : comp (z i) j = [] := comp_of_ge (by rw [(z1 i).length]; omega)
      obtain ⟨C⟩ := coll_short (L := lang G) (w j) []
      rw [e1, e2]
      exact ⟨C.mono (by simp)⟩
  let C := fun i j => (hcoll i j).some
  have hfin : (R.nf '' {u | u.length ≤ U}).Finite := (List.finite_length_le A U).image _
  let I := hfin.toFinset
  have hI : I.card ≤ cnt U := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact R.count U
  have mem : ∀ u : List A, u.length ≤ U → R.nf u ∈ I := fun u hu =>
    hfin.mem_toFinset.mpr ⟨u, hu, rfl⟩
  let rec' : Fin (D+1) → Fin f → Bool × I × I := fun i j =>
    (decide (0 < (C i j).e), ⟨R.nf (C i j).l, mem _ (by have := (C i j).short; omega)⟩,
      ⟨R.nf (C i j).r, mem _ (by have := (C i j).short; omega)⟩)
  have hcard : Fintype.card (Fin f → Bool × I × I) < Fintype.card (Fin (D+1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_coe]
    refine Nat.lt_succ_of_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ?_) _)
    rw [sq]; exact Nat.mul_le_mul hI hI
  obtain ⟨i, i', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt rec' hcard
  have hrec : ∀ j < G.fan X, decide (0 < (C i j).e) = decide (0 < (C i' j).e) ∧
      R.nf (C i j).l = R.nf (C i' j).l ∧ R.nf (C i j).r = R.nf (C i' j).r := by
    intro j hj
    have := congrFun he ⟨j, hj.trans_le (hF X)⟩
    simp only [rec', Prod.mk.injEq, Subtype.mk.injEq] at this
    exact this
  obtain ⟨v, vs', rfl⟩ : ∃ v vs', vs = v :: vs' := by
    cases vs with
    | nil => simp at hv
    | cons v vs => exact ⟨v, vs, rfl⟩
  have form : ∀ x : Tup A, x.length = G.fan X → (List.range (G.fan X)).map (comp x) = x := by
    intro x hx; rw [← hx]; exact comp_range x
  have hsumy : ∑ j ∈ range (G.fan X), (comp y j).length = total y := by
    rw [← hylen]; exact sum_comp_length y
  have key := records_determine (τ := τ) (L := lang G) (hF X |>.trans hfh) hS
    (v := v) (vs := vs') (by simpa using hv) (comp y) w (fun j hj => (hw j hj).1)
    (fun j hj => (hw j hj).2.2.1) (by rw [form y hylen]; exact hyL)
    (fun j hj => (hw j hj).2.2.2) (by rw [hsumy]; exact hmin)
    (fun j => R.nf (C i j).l) (fun j => R.nf (C i j).r)
    (z := comp (z i)) (z' := comp (z i')) (b := fun _ => U)
    (by rw [form _ (z1 i).length]; exact hacc _ (z1 i))
    (by rw [form _ (z1 i').length]; exact hacc _ (z1 i')) (C i) (C i')
    (fun j hj => by simpa using (hrec j hj).1)
    (fun j _ => ⟨R.eqv _, (R.len _).symm⟩)
    (fun j hj => ⟨by simpa only [(hrec j hj).2.1] using R.eqv (C i' j).l,
      by simpa only [(hrec j hj).2.1] using (R.len (C i' j).l).symm⟩)
    (fun j _ => ⟨R.eqv _, (R.len _).symm⟩)
    (fun j hj => ⟨by simpa only [(hrec j hj).2.2] using R.eqv (C i' j).r,
      by simpa only [(hrec j hj).2.2] using (R.len (C i' j).r).symm⟩)
  rw [← (z1 i).length, sum_comp_length, (z1 i).length, ← (z1 i').length, sum_comp_length] at key
  have hsep : ∀ a b : Fin (D+1), a < b → total (z a) < total (z b) := by
    intro a b hab
    have h1 := z4 a
    have h2 := z3 b
    have : (a.val+1)*(t+1) ≤ b.val*(t+1) := Nat.mul_le_mul_right _ hab
    have e : (a.val+1)*(t+1) = a.val*(t+1) + (t+1) := by ring
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd key (hsep _ _ h).ne
  · exact absurd key (hsep _ _ h).ne'

/-! ### Putting the pieces together -/

theorem DerH.erase {n : ℕ} {X : N} {y : Tup (Mk A)} (h : DerH (marked G) n X y) :
    DerH G n X (erT y) := by
  induction h with
  | node h ys _ ih => rw [eval_er]; exact DerH.node (G := G) (r := erR _) h _ ih

theorem fill_er : ∀ vs y : Tup (Mk A), er (fill vs y) = fill (erT vs) (erT y)
  | [], _ => by simp [fill, erT]
  | v :: vs, [] => rfl
  | v :: vs, y :: ys => by
    simp only [fill, er_append, erT, List.map_cons]
    rw [fill_er vs ys]; rfl

theorem er_length (w : List (Mk A)) : (er w).length = w.length := by simp [er]

theorem total_er (y : Tup (Mk A)) : total (erT y) = total y := by
  simp [total, erT, Function.comp_def, er_length]

/-- All letters unmarked. -/
def plain (w : List A) : List (Mk A) := w.map fun a => (a, false)

theorem er_plain (w : List A) : er (plain w) = w := by simp [er, plain, Function.comp_def]

theorem plain_plain (w : List A) : Plain (plain w) := by
  simp [Plain, mk, plain, List.countP_map, Function.comp_def]

theorem lang_marked {w : List (Mk A)} : w ∈ lang (marked G) ↔ er w ∈ lang G :=
  ⟨fun h => Der.erase h, fun h => Der.lift h [w] rfl⟩

theorem mk_comp_le (y : Tup (Mk A)) (j : ℕ) : mk (comp y j) ≤ mkT y := by
  induction y generalizing j with
  | nil => simp [comp, mk]
  | cons x y ih =>
    cases j with
    | zero => simp [comp, mkT]
    | succ j =>
      have := ih j
      simp only [comp, mkT, List.getElem?_cons_succ, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem rep_type_pow (w : List A) (n : ℕ) : τ.ty (rep w n) = τ.ty w ^ n := by
  induction n with
  | zero => simp [τ.nil]
  | succ n ih => rw [rep_succ, τ.app, ih, pow_succ']

theorem rep_mul (w : List A) (m n : ℕ) : rep (rep w m) n = rep w (m*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [rep_succ, ih, ← rep_add]; congr 1; ring

/-- A partial word and a word that fits it: reduce each slot and mark the blocks. -/
theorem reduced_word {c b : ℕ} {cnt : ℕ → ℕ} (R : NForm τ L c b cnt) : ∀ (Q : List (A ⊕ T))
    (w : List A), Fits τ Q w → ∃ bs : List (List A), bs.length ≤ Q.length*(b+1) ∧
      (∀ x ∈ bs, x ≠ [] ∧ ∃ u j, x = rep u j ∧ u.length ≤ c+1) ∧ MFits τ Q (blocks bs) ∧
      WEq L w bs.flatten ∧ bs.flatten.length = w.length
  | [], w, h => ⟨[], by simp, by simp, rfl, by
      have h : w = [] := h
      rw [h]; exact ⟨WEq.refl _, rfl⟩⟩
  | Sum.inl a :: Q, w, ⟨v, h, hv⟩ => by
    obtain ⟨bs, h1, h2, h3, h4, h5⟩ := reduced_word R Q v hv
    refine ⟨[a] :: bs, ?_, ?_, ⟨blocks bs, rfl, h3⟩, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by simp, [a], 1, by simp [rep_succ], by simp⟩
      · exact h2 x hx
    · rw [h]; exact (WEq.refl [a]).app h4
    · rw [h]; simp [h5]
  | Sum.inr t :: Q, w, ⟨u, v, h, hu, hv⟩ => by
    obtain ⟨bs, h1, h2, h3, h4, h5⟩ := reduced_word R Q v hv
    obtain ⟨cs, c1, c2, c3⟩ := R.pow u
    refine ⟨cs ++ bs, ?_, ?_, ⟨blocks cs, blocks bs, blocks_append _ _, hd_blocks _, ?_, h3⟩, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul, List.length_append]; omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨x1, u, j, x2, x3⟩ := c3 x hx
        exact ⟨x1, u, j, x2, by omega⟩
      · exact h2 x hx
    · rw [er_blocks, c2, R.typ, hu]
    · rw [h, List.flatten_append, c2]; exact (R.eqv u).app h4
    · rw [h, List.flatten_append, c2]; simp [R.len, h5]

/-- The height bound of Lemma 4.2 for K blocks. -/
def heightB (ν θ f K : ℕ) : ℕ := ν * (((K+1)*θ)*(((K+1)*θ)*2))^f

/-- The bound on unmarked subtrees. -/
def subB (cnt : ℕ → ℕ) (Δ f t V n : ℕ) : ℕ := t + (2 * cnt (7*Δ*(n*V+1) + n*t)^2)^f * (t+1)

theorem completion_bound [Finite A] [Fintype T] [Fintype N] (hG : Trim G) {t V r : ℕ}
    (hT : ThickLE G t) (hV : ∀ X r, (X, r) ∈ G.rules → (vars r.body.flatten).length ≤ V)
    (hr : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r)
    {f h : ℕ} (hF : ∀ X, G.fan X ≤ f) (hfh : f ≤ h) (h2 : 2 ≤ h)
    (hS : ∀ k, 0 < k → k ≤ h → SubD τ (lang G) k) {c b M : ℕ} {cnt : ℕ → ℕ}
    (hcnt : Monotone cnt) (R : NForm τ (lang G) c b cnt) (hM : 0 < M)
    (hM' : ∀ x : T, x^M * x^M = x^M)
    (Q : List (A ⊕ T)) (hQ : ∃ w ∈ lang G, Fits τ Q w) :
    ∃ w ∈ lang G, Fits τ Q w ∧
      let H := heightB (Fintype.card N) (Fintype.card T) f (Q.length*(b+1))
      let U := subB cnt ((c+1)*M) f t V H
      w.length ≤ Q.length*(b+1)*(H*(t+r*U)) + U := by
  classical
  -- a shortest completion
  have hex : ∃ n, ∃ w ∈ lang G, Fits τ Q w ∧ w.length = n := by
    obtain ⟨w, h1, h2⟩ := hQ; exact ⟨_, w, h1, h2, rfl⟩
  obtain ⟨w₀, w1, w2, w3⟩ := Nat.find_spec hex
  have wmin : ∀ w ∈ lang G, Fits τ Q w → w₀.length ≤ w.length := fun w h1 h2 => by
    rw [w3]; exact Nat.find_min' hex ⟨w, h1, h2, rfl⟩
  obtain ⟨bs, b1, b2, b3, b4, b5⟩ := reduced_word R Q w₀ w2
  let χ := blocks bs
  have hχL : er χ ∈ lang G := by
    rw [er_blocks]; simpa using (b4 [] []).mp (by simpa using w1)
  have hχM : χ ∈ lang (marked G) := lang_marked.mpr hχL
  have hχl : χ.length = w₀.length := by rw [← er_length, er_blocks, b5]
  have hmin : ∀ w ∈ lang (marked G), w.foldl (sigStep τ) ([], 1) = χ.foldl (sigStep τ) ([], 1) →
      χ.length ≤ w.length := by
    intro w hw he
    rw [hχl, ← er_length w]
    exact wmin _ (lang_marked.mp hw) (b3.transfer (sig_of_run he))
  refine ⟨er χ, hχL, b3.transfer rfl, ?_⟩
  intro H U
  set K := Q.length*(b+1) with hK
  -- the height
  let col : List (T × A) × T → Fin (K+1) × T := fun q => (⟨min q.1.length K, by omega⟩, q.2)
  have hh := height_bound (G := marked G) (f := f) (δ := sigStep τ) hF ([], 1) col hχM (by
    intro p u p' u' h h' he
    have m1 := (run_marks (τ := τ) h).trans ((mk_blocks bs).trans b1)
    have m2 := (run_marks (τ := τ) h').trans ((mk_blocks bs).trans b1)
    simp only [col, Prod.mk.injEq, Fin.mk.injEq] at he
    refine state_known h h' ?_ he.2
    have := he.1
    unfold run at this
    omega) hmin
  have hHeq : Fintype.card (N × (Fin f → (Fin (K+1) × T) × (Fin (K+1) × T) × Bool)) = H := by
    simp only [H, heightB, hK, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
  rw [hHeq] at hh
  -- subtrees without marks
  have hsub : ∀ {n : ℕ} {X : N} {y vs : Tup (Mk A)}, DerH (marked G) n X y → n ≤ H →
      Ctx (marked G) X vs → fill vs y = χ → mkT y = 0 → total y ≤ U := by
    intro n X y vs hy hn hv he hm
    have hyl : y.length = G.fan X := hy.der.length
    have hvl : vs.length = G.fan X + 1 := hv.length
    by_cases h0 : total y = 0
    · omega
    have hplain : ∀ j, Plain (comp y j) := fun j => Nat.le_zero.mp ((mk_comp_le y j).trans hm.le)
    have hbase : ∀ j, j < G.fan X → comp y j ≠ [] → ∃ w : List A, w ≠ [] ∧ w.length ≤ (c+1)*M ∧
        τ.ty w * τ.ty w = τ.ty w ∧ FacOf w (er (comp y j)) := by
      intro j hj hne
      obtain ⟨p, q, hp⟩ := fill_factor (vs := vs) (y := y) (by omega) j (by omega)
      rw [he, List.append_assoc] at hp
      obtain ⟨x, hx, p', q', hx'⟩ := plain_factor bs hp (hplain j) hne
      obtain ⟨x1, u, m, x2, x3⟩ := b2 x hx
      have hu : u ≠ [] := by
        rintro rfl
        apply x1
        rw [x2]; simp [rep]
      refine ⟨rep u M, ?_, ?_, ?_, m, p', q' ++ rep u ((M-1)*m), ?_⟩
      · obtain ⟨M, rfl⟩ : ∃ k, M = k+1 := ⟨M-1, by omega⟩
        rw [rep_succ]; simp [hu]
      · rw [rep_length, mul_comm]; exact Nat.mul_le_mul_right _ x3
      · rw [rep_type_pow]; exact hM' _
      · rw [← List.append_assoc, hx', x2, ← rep_add, rep_mul]
        congr 1
        obtain ⟨M, rfl⟩ : ∃ k, M = k+1 := ⟨M-1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
    obtain ⟨j₀, hj₀, hne₀⟩ : ∃ j < G.fan X, comp y j ≠ [] := by
      by_contra hc
      push_neg at hc
      apply h0
      rw [← sum_comp_length]
      exact Finset.sum_eq_zero fun j hj => by
        rw [hc j (hyl ▸ mem_range.mp hj)]; rfl
    obtain ⟨u₀, u1, u2, u3, u4⟩ := hbase j₀ hj₀ hne₀
    have hall : ∀ j, ∃ w : List A, j < G.fan X → w ≠ [] ∧ w.length ≤ (c+1)*M ∧
        τ.ty w * τ.ty w = τ.ty w ∧ FacOf w (comp (erT y) j) := by
      intro j
      by_cases hj : j < G.fan X
      · by_cases hc : comp y j = []
        · exact ⟨u₀, fun _ => ⟨u1, u2, u3, by rw [comp_er, hc]; exact ⟨0, [], [], rfl⟩⟩⟩
        · obtain ⟨w, hw⟩ := hbase j hj hc
          exact ⟨w, fun _ => by rw [comp_er]; exact hw⟩
      · exact ⟨[], fun h => (hj h).elim⟩
    choose w hw using hall
    have hacc : ∀ z, Der G X z → fill (erT vs) z ∈ lang G := by
      intro z hz
      have e : erT (z.map plain) = z := by
        simp [erT, Function.comp_def, er_plain]
      have := lang_marked.mp (hv.accepts (hz.lift (z.map plain) e))
      rwa [fill_er, e] at this
    have hb := subtree_bound (τ := τ) (Δ := (c+1)*M) hG hT hV hF hfh h2 hS R hy.erase
      (vs := erT vs) (by simpa [erT] using hvl) hacc w hw (by
        intro y' ht hL
        let yh : Tup (Mk A) := (List.range (G.fan X)).map fun j => plain (y' j)
        have e : erT yh = (List.range (G.fan X)).map y' := by
          simp [erT, yh, Function.comp_def, er_plain]
        have hrun := run_fill_plain (τ := τ) (vs := vs) (y := yh) (y' := y) ([], 1) (by
          rw [← comp_range y, hyl, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
            List.forall₂_same]
          intro j hj
          refine ⟨plain_plain _, hplain j, ?_⟩
          rw [er_plain, ht j (List.mem_range.mp hj), comp_er])
        rw [he] at hrun
        have hlen := hmin _ (lang_marked.mpr (by rw [fill_er, e]; exact hL)) hrun
        rw [← he, length_fill (by omega), length_fill (by simp [yh, hvl]),
          ← total_er yh, e, total_map] at hlen
        rw [total_er]; omega)
    rw [total_er] at hb
    refine hb.trans ?_
    have hU' : 7*((c+1)*M)*(n*V+1) + n*t ≤ 7*((c+1)*M)*(H*V+1) + H*t :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _))
        (Nat.mul_le_mul_right _ hn)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hcnt hU') _)) _)) _
  -- all nodes
  have hall : ∀ {n : ℕ} {X : N} {y : Tup (Mk A)}, DerH (marked G) n X y → n ≤ H →
      ∀ vs, Ctx (marked G) X vs → fill vs y = χ → total y ≤ mkT y * (n*(t+r*U)) + U := by
    intro n X y hy
    induction hy with
    | @node n X ρ hρ ys kids ih =>
      intro hn vs hv he
      by_cases hm : mkT (ρ.eval ys) = 0
      · have := hsub (.node hρ ys kids) hn hv he hm
        omega
      have hl : ∀ i < ρ.rank, (ys i).length = (marked G).fan (ρ.child i) := fun i hi =>
        (kids i hi).der.length
      rw [total_eval hρ hl]
      have hk : ∀ i ∈ range ρ.rank, total (ys i) ≤ mkT (ys i) * (n*(t+r*U)) + U := by
        intro i hi
        have hi := mem_range.mp hi
        refine ih i hi (by omega) (down vs ρ i ys)
          (.step hv hρ hi ys fun j hj _ => (kids j hj).der) ?_
        rw [fill_down hρ hi hv.length ys (hl i hi), Function.update_eq_self, he]
      have hs := Finset.sum_le_sum hk
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hs
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at hs
      have hmk := mkT_eval hρ hl
      have hlet : letters ρ.body.flatten ≤ t := by
        have := ruleMu_le hT (show (X, erR ρ) ∈ G.rules from hρ)
        have e : letters (erR ρ).body.flatten = letters ρ.body.flatten := by
          simp only [erR, flatten_er, letters_er]
        omega
      have hrk : ρ.rank * U ≤ r * U := Nat.mul_le_mul_right _ (hr X (erR ρ) hρ)
      have h3 := Nat.mul_le_mul_right (n*(t+r*U)) hmk
      have h4 : 1 * (t+r*U) ≤ mkT (ρ.eval ys) * (t+r*U) :=
        Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hm)
      have e : mkT (ρ.eval ys) * ((n+1)*(t+r*U)) =
        mkT (ρ.eval ys) * (n*(t+r*U)) + mkT (ρ.eval ys) * (t+r*U) := by ring
      omega
  have hfin := hall hh le_rfl [[], []] .root (by simp [fill])
  have e1 : total [χ] = (er χ).length := by simp [total, er_length]
  have e2 : mkT [χ] ≤ K := by
    have : mkT [χ] = mk χ := by simp [mkT]
    rw [this]; exact (mk_blocks bs).trans b1
  rw [e1] at hfin
  exact hfin.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ e2) _)

end P13.General
