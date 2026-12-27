import P13.GeneralJoins
import P13.GeneralMarked

/-! Corollary 3.6 for arbitrary MCFGs: short representatives and short contexts.
The last letter of every nonempty component of a yield is moved to the word that follows it.
Then the inner words are nonempty, whatever the words around the yield are. The
short contexts come from Theorem 2.9 with the words around as slots. -/
namespace P13.General

open Finset

variable {A N T : Type*} [Monoid T] {τ : Typing A T} {L : Set (List A)} {G : Grammar A N}

/-- Every completable partial word has a completion of length at most B(|Q|). -/
def Completes (τ : Typing A T) (L : Set (List A)) (B : ℕ → ℕ) : Prop :=
  Monotone B ∧ ∀ Q : List (A ⊕ T), (∃ w ∈ L, Fits τ Q w) → ∃ w ∈ L, Fits τ Q w ∧ w.length ≤ B Q.length

/-- Equal types and the same contexts. -/
def TEq (τ : Typing A T) (L : Set (List A)) (x y : Tup A) : Prop :=
  typ τ x = typ τ y ∧ ∀ D : Tup A, D.length = x.length + 1 → Inner D → (fill D x ∈ L ↔ fill D y ∈ L)

theorem typ_len {x y : Tup A} (h : typ τ x = typ τ y) : x.length = y.length := by
  simpa [typ] using congrArg List.length h

theorem TEq.symm {x y : Tup A} (h : TEq τ L x y) : TEq τ L y x :=
  ⟨h.1.symm, fun D hD hi => (h.2 D (by rw [typ_len h.1]; exact hD) hi).symm⟩

theorem TEq.trans {x y z : Tup A} (h : TEq τ L x y) (h' : TEq τ L y z) : TEq τ L x z :=
  ⟨h.1.trans h'.1, fun D hD hi =>
    (h.2 D hD hi).trans (h'.2 D (by rw [← typ_len h.1]; exact hD) hi)⟩

theorem TEq.refl (x : Tup A) : TEq τ L x x := ⟨rfl, fun _ _ _ => Iff.rfl⟩

theorem teq_of_shared {h : ℕ} (hS : ∀ k, 0 < k → k ≤ h → SubD τ L k) {x y : Tup A}
    (hl : x.length ≤ h) (hx : ∀ u ∈ x, u ≠ []) (hy : ∀ u ∈ y, u ≠ []) (ht : typ τ x = typ τ y)
    {D : Tup A} (hD : D.length = x.length + 1) (hi : Inner D) (h1 : fill D x ∈ L)
    (h2 : fill D y ∈ L) : TEq τ L x y := by
  refine ⟨ht, ?_⟩
  rcases Nat.eq_zero_or_pos x.length with h0 | h0
  · have e1 : x = [] := List.length_eq_zero_iff.mp h0
    have e2 : y = [] := List.length_eq_zero_iff.mp (by rw [← typ_len ht, h0])
    rw [e1, e2]; exact fun _ _ _ => Iff.rfl
  have hr : List.Forall₂ (fun a b => a ≠ [] ∧ b ≠ [] ∧ τ.ty a = τ.ty b) x y := by
    clear hl h1 h2 hD hi h0
    induction x generalizing y with
    | nil => cases y with
      | nil => exact .nil
      | cons b y => simp [typ] at ht
    | cons a x ih => cases y with
      | nil => simp [typ] at ht
      | cons b y =>
        simp only [typ, List.map_cons, List.cons.injEq] at ht
        exact .cons ⟨hx a (by simp), hy b (by simp), ht.1⟩
          (ih (fun u hu => hx u (by simp [hu])) (fun u hu => hy u (by simp [hu])) ht.2)
  have hr' : List.Forall₂ (fun a b => a ≠ [] ∧ b ≠ [] ∧ τ.ty a = τ.ty b) y x :=
    hr.flip.imp fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩
  intro E hE hiE
  exact ⟨fun h => hS _ h0 hl x y rfl hr D E hD hE hi hiE h1 h2 h,
    fun h => hS _ h0 hl y x (typ_len ht).symm hr' D E hD hE hi hiE h2 h1 h⟩

/-! ### Partial words from contexts -/

/-- The partial word E[t]. -/
def pctx : Tup A → List T → List (A ⊕ T)
  | v :: vs, t :: ts => v.map Sum.inl ++ Sum.inr t :: pctx vs ts
  | v :: _, [] => v.map Sum.inl
  | [], _ => []

theorem fits_letters {Q : List (A ⊕ T)} : ∀ (v : List A) {w : List A},
    Fits τ (v.map Sum.inl ++ Q) w ↔ ∃ u, w = v ++ u ∧ Fits τ Q u
  | [], w => by simp
  | a :: v, w => by
    simp only [List.map_cons, List.cons_append, Fits, fits_letters v]
    constructor
    · rintro ⟨_, rfl, u, rfl, h⟩; exact ⟨u, rfl, h⟩
    · rintro ⟨u, rfl, h⟩; exact ⟨_, rfl, u, rfl, h⟩

theorem fits_pctx : ∀ {vs : Tup A} {ts : List T} {w : List A}, vs.length = ts.length + 1 →
    (Fits τ (pctx vs ts) w ↔ ∃ x : Tup A, typ τ x = ts ∧ w = fill vs x)
  | [], _, _, h => by simp at h
  | v :: vs, [], w, h => by
    have : vs = [] := by simpa using h
    subst this
    have e : pctx [v] ([] : List T) = v.map Sum.inl ++ [] := by simp [pctx]
    rw [e, fits_letters]
    constructor
    · rintro ⟨u, rfl, hu⟩
      have hu : u = [] := hu
      exact ⟨[], rfl, by simp [fill, hu]⟩
    · rintro ⟨x, hx, rfl⟩
      have : x = [] := by simpa [typ] using hx
      subst this
      exact ⟨[], by simp [fill], rfl⟩
  | v :: vs, t :: ts, w, h => by
    simp only [pctx, fits_letters, Fits, fits_pctx (vs := vs) (ts := ts) (by simpa using h)]
    constructor
    · rintro ⟨_, rfl, u, _, rfl, hu, x, hx, rfl⟩
      exact ⟨u :: x, by simp [typ, hu, ← hx], by simp [fill]⟩
    · rintro ⟨x, hx, rfl⟩
      cases x with
      | nil => simp [typ] at hx
      | cons u x =>
        simp only [typ, List.map_cons, List.cons.injEq] at hx
        exact ⟨_, by simp only [fill, List.append_assoc], u, _, rfl, hx.1, x, hx.2, rfl⟩

omit [Monoid T] in
theorem pctx_length : ∀ {vs : Tup A} {ts : List T}, vs.length = ts.length + 1 →
    (pctx vs ts).length = total vs + ts.length
  | [], _, h => by simp at h
  | v :: vs, [], h => by
    have : vs = [] := by simpa using h
    subst this; simp [pctx, total]
  | v :: vs, t :: ts, h => by
    have := pctx_length (vs := vs) (ts := ts) (by simpa using h)
    simp only [pctx, total, List.length_append, List.length_map, List.length_cons, List.map_cons,
      List.sum_cons] at this ⊢
    omega

/-- The words around a tuple and its components in exchanged roles. -/
theorem fill_dual : ∀ {D z : Tup A}, D.length = z.length + 1 → ∀ u : List A,
    fill (u :: (z ++ [[]])) D = u ++ fill D z
  | [], _, h, _ => by simp at h
  | d :: D, [], h, u => by
    have : D = [] := by simpa using h
    subst this; simp [fill]
  | d :: D, z :: zs, h, u => by
    have := fill_dual (D := D) (z := zs) (by simpa using h) z
    simp only [List.cons_append, fill, this]; simp

theorem inner_of_mask {D E : Tup A} (h : mask D = mask E) (hD : Inner D) : Inner E := by
  intro x hx h0
  have h1 : (mask E).tail.dropLast = (mask D).tail.dropLast := by rw [h]
  have h2 : ∀ F : Tup A, (mask F).tail.dropLast = F.tail.dropLast.map List.isEmpty := by
    intro F; simp [mask, List.map_tail, List.map_dropLast]
  rw [h2, h2] at h1
  have : true ∈ E.tail.dropLast.map List.isEmpty := List.mem_map.mpr ⟨x, hx, by simp [h0]⟩
  rw [h1] at this
  obtain ⟨y, hy, hy'⟩ := List.mem_map.mp this
  exact hD y hy (List.isEmpty_iff.mp hy')

/-- Step 2 of Corollary 3.6: a tuple accepted by some context is accepted by a short one
in which the same words are empty. -/
theorem short_context {B : ℕ → ℕ} (hB : Completes τ L B) {D z : Tup A}
    (hD : D.length = z.length + 1) (hL : fill D z ∈ L) :
    ∃ E : Tup A, mask E = mask D ∧ fill E z ∈ L ∧ total E ≤ B (total z + z.length + 1) := by
  have hl : ([] :: (z ++ [[]]) : Tup A).length = (typ τ D).length + 1 := by simp [typ, hD]
  obtain ⟨w, h1, h2, h3⟩ := hB.2 (pctx ([] :: (z ++ [[]])) (typ τ D))
    ⟨_, hL, (fits_pctx hl).mpr ⟨D, rfl, by rw [fill_dual hD]; rfl⟩⟩
  obtain ⟨E, hE, rfl⟩ := (fits_pctx hl).mp h2
  have hEl : E.length = z.length + 1 := by rw [typ_len hE, hD]
  rw [fill_dual hEl] at h1 h3
  refine ⟨E, mask_of_typ hE, by simpa using h1, ?_⟩
  rw [pctx_length hl, List.nil_append, length_fill hEl] at h3
  have e : total ([] :: (z ++ [[]])) + (typ τ D).length = total z + z.length + 1 := by
    simp [total, typ, hD]; omega
  rw [e] at h3
  omega

/-! ### Moving the last letters -/

def lastL (u : List A) : List A := u.getLast?.toList

def moveIt (y : Tup A) : List (Item A) := y.map fun u => ([], lastL u, !u.dropLast.isEmpty)

theorem drop_last (u : List A) : u.dropLast ++ lastL u = u := by
  rcases List.eq_nil_or_concat u with rfl | ⟨v, a, rfl⟩ <;> simp [lastL]

theorem move_letters (y : Tup A) :
    ((moveIt y).map fun x => x.1.length + x.2.1.length).sum ≤ y.length := by
  induction y with
  | nil => simp [moveIt]
  | cons u y ih =>
    have : (lastL u).length ≤ 1 := by
      rcases List.eq_nil_or_concat u with rfl | ⟨v, a, rfl⟩ <;> simp [lastL]
    simp only [moveIt, List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem full_move (y : Tup A) : full (moveIt y) (y.map List.dropLast) = y := by
  induction y with
  | nil => rfl
  | cons u y ih =>
    simp only [moveIt, List.map_cons, full, List.nil_append, drop_last]
    exact congrArg _ ih

theorem quiet_move (y : Tup A) : Quiet (moveIt y) (y.map List.dropLast) := by
  induction y with
  | nil => trivial
  | cons u y ih => exact ⟨by simp, ih⟩

theorem total_ctxOf : ∀ (it : List (Item A)) (vs : Tup A) (v : List A), vs.length = it.length →
    total (ctxOf v vs it) = v.length + total vs + (it.map fun x => x.1.length + x.2.1.length).sum
  | [], vs, v, h => by
    have : vs = [] := by simpa using h
    subst this; simp [ctxOf, total]
  | (p, r, b) :: it, v' :: vs, v, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    cases b with
    | true =>
      have := total_ctxOf it vs (r ++ v') h
      simp only [ctxOf, total, List.map_cons, List.sum_cons, List.length_append] at this ⊢
      omega
    | false =>
      have := total_ctxOf it vs (v ++ p ++ r ++ v') h
      simp only [ctxOf, total, List.map_cons, List.sum_cons, List.length_append] at this ⊢
      omega
  | _ :: _, [], _, h => by simp at h

theorem unpick : ∀ (it : List (Item A)) (es : Tup A), es.length = it.length → Quiet it es →
    ∀ P : Tup A, typ τ P = typ τ (pick it es) → ∃ es' : Tup A, pick it es' = P ∧
      es'.length = it.length ∧ Quiet it es' ∧ typ τ es' = typ τ es
  | [], es, h, _, P, hP => by
    have : es = [] := by simpa using h
    subst this
    have : P = [] := by simpa [typ, pick] using hP
    exact ⟨[], this.symm, rfl, trivial, rfl⟩
  | (p, r, true) :: it, e :: es, h, hq, P, hP => by
    cases P with
    | nil => simp [typ, pick] at hP
    | cons u P =>
      simp only [typ, pick, List.map_cons, List.cons.injEq] at hP
      obtain ⟨es', h1, h2, h3, h4⟩ := unpick it es (by simpa using h) hq.2 P hP.2
      exact ⟨u :: es', by simp [pick, h1], by simp [h2], ⟨by simp, h3⟩, by
        simp only [typ, List.map_cons, hP.1] at h4 ⊢; rw [h4]⟩
  | (p, r, false) :: it, e :: es, h, hq, P, hP => by
    obtain ⟨es', h1, h2, h3, h4⟩ := unpick it es (by simpa using h) hq.2 P hP
    refine ⟨[] :: es', by simp [pick, h1], by simp [h2], ⟨fun _ => rfl, h3⟩, ?_⟩
    rw [hq.1 rfl]
    simp only [typ, List.map_cons] at h4 ⊢; rw [h4]
  | _ :: _, [], h, _, _, _ => by simp at h

theorem pick_ne (y : Tup A) : ∀ u ∈ pick (moveIt y) (y.map List.dropLast), u ≠ [] := by
  induction y with
  | nil => simp [moveIt, pick]
  | cons x y ih =>
    intro u hu
    rcases hx : x.dropLast with _ | ⟨a, v⟩
    · simp only [moveIt, List.map_cons, hx, List.isEmpty_nil, Bool.not_true, pick] at hu
      exact ih u hu
    · simp only [moveIt, List.map_cons, hx, List.isEmpty_cons, Bool.not_false, pick] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · exact ih u hu

theorem typ_full : ∀ (it : List (Item A)) {es es' : Tup A}, typ τ es = typ τ es' →
    typ τ (full it es) = typ τ (full it es')
  | [], _, _, _ => rfl
  | (p, r, b) :: it, [], [], _ => rfl
  | (p, r, b) :: it, [], _ :: _, h => by simp [typ] at h
  | (p, r, b) :: it, _ :: _, [], h => by simp [typ] at h
  | (p, r, b) :: it, e :: es, e' :: es', h => by
    simp only [typ, List.map_cons, List.cons.injEq] at h
    have ih := typ_full it (es := es) (es' := es') h.2
    simp only [typ] at ih
    simp only [full, typ, List.map_cons, τ.app, h.1, ih]

theorem ne_of_typ {x y : Tup A} (h : typ τ x = typ τ y) (hx : ∀ u ∈ x, u ≠ []) : ∀ u ∈ y, u ≠ [] := by
  intro u hu h0
  have h1 := mask_of_typ h
  have : true ∈ mask x := by
    rw [h1]; exact List.mem_map.mpr ⟨u, hu, by simp [h0]⟩
  obtain ⟨v, hv, hv'⟩ := List.mem_map.mp this
  exact hx v hv (List.isEmpty_iff.mp hv')

/-- Step 1 of Corollary 3.6, for tuples with possibly empty components and any words around. -/
theorem short_yield_equiv {B : ℕ → ℕ} (hB : Completes τ L B) {h : ℕ}
    (hS : ∀ k, 0 < k → k ≤ h → SubD τ L k) {us y : Tup A} (hu : us.length = y.length + 1)
    (hy : y.length ≤ h) (hL : fill us y ∈ L) :
    ∃ y' : Tup A, typ τ y' = typ τ y ∧ total y' ≤ B (total us + 2 * y.length) + y.length ∧
      ∀ w : Tup A, w.length = y.length + 1 → (fill w y ∈ L ↔ fill w y' ∈ L) := by
  let it := moveIt y
  let es := y.map List.dropLast
  have hit : it.length = y.length := by simp [it, moveIt]
  have hes : es.length = it.length := by simp [es, hit]
  have hq : Quiet it es := quiet_move y
  have hf : full it es = y := full_move y
  have hr : ∀ x ∈ it, x.2.2 = true → x.2.1 ≠ [] := by
    intro x hx hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    rcases List.eq_nil_or_concat u with rfl | ⟨v, a, rfl⟩
    · simp at hb
    · simp [lastL]
  have hlast : (it.map fun x => x.1.length + x.2.1.length).sum ≤ y.length := move_letters y
  obtain ⟨u, us', rfl⟩ : ∃ u us', us = u :: us' := by
    cases us with
    | nil => simp at hu
    | cons u us' => exact ⟨u, us', rfl⟩
  have hu' : us'.length = it.length := by rw [hit]; simpa using hu
  let P₀ := pick it es
  have hPk : P₀.length ≤ y.length := (pick_length_le it es).trans (by simp [es])
  have hCl : (ctxOf u us' it).length = P₀.length + 1 := ctxOf_length it us' es u hu' hes
  have hCl' : (ctxOf u us' it).length = (typ τ P₀).length + 1 := by simpa [typ] using hCl
  have hL' : fill (ctxOf u us' it) P₀ ∈ L := by
    rw [← fill_full it us' es u hu' hes hq, hf]; exact hL
  obtain ⟨w, w1, w2, w3⟩ := hB.2 (pctx (ctxOf u us' it) (typ τ P₀))
    ⟨_, hL', (fits_pctx hCl').mpr ⟨P₀, rfl, rfl⟩⟩
  obtain ⟨P, hP, rfl⟩ := (fits_pctx hCl').mp w2
  obtain ⟨es', e1, e2, e3, e4⟩ := unpick (τ := τ) it es hes hq P hP
  have hPl : P.length = P₀.length := typ_len hP
  have hne : ∀ v ∈ P₀, v ≠ [] := pick_ne y
  have hT : TEq τ L P₀ P := teq_of_shared hS (hPk.trans hy) hne (ne_of_typ hP.symm hne) hP.symm
    hCl (inner_ctxOf hr us' u) hL' w1
  refine ⟨full it es', ?_, ?_, ?_⟩
  · rw [typ_full it e4, hf]
  · have hlen : (fill (u :: us') (full it es')).length = (u :: us').length.pred.pred * 0 +
        (total (u :: us') + total (full it es')) := by
      have : (full it es').length = y.length := by
        rw [typ_len (typ_full (τ := τ) it e4), hf]
      rw [length_fill (by rw [this, hu])]; simp
    rw [fill_full it us' es' u hu' e2 e3, e1] at hlen
    rw [pctx_length hCl', total_ctxOf it us' u hu'] at w3
    have hts : (typ τ P₀).length ≤ y.length := by simpa [typ] using hPk
    have hmono := hB.1 (show u.length + total us' + (it.map fun x =>
      x.1.length + x.2.1.length).sum + (typ τ P₀).length ≤ total (u :: us') + 2 * y.length by
        simp only [total, List.map_cons, List.sum_cons] at *; omega)
    omega
  · intro w hw
    obtain ⟨v, ws, rfl⟩ : ∃ v ws, w = v :: ws := by
      cases w with
      | nil => simp at hw
      | cons v ws => exact ⟨v, ws, rfl⟩
    have hws : ws.length = it.length := by rw [hit]; simpa using hw
    have := hT.2 (ctxOf v ws it) (ctxOf_length it ws es v hws hes) (inner_ctxOf hr ws v)
    rw [← e1, ← fill_full it ws es' v hws e2 e3] at this
    rw [← this, ← fill_full it ws es v hws hes hq, hf]

/-! ### Names -/

theorem total_add (y : List A) (p : Cut A) : total (add y p).2 = y.length + total p.2 := by
  rcases y with _ | ⟨a, y⟩
  · simp [add]
  by_cases hp : Starts p
  · obtain ⟨E, z, zs, rfl⟩ := hp; simp [add_starts, total]; omega
  · rw [add_new _ _ hp]; simp [total]

theorem total_trace : ∀ {vs y : Tup A}, vs.length = y.length + 1 → total (trace vs y).2 = total y
  | [], _, h => by simp at h
  | v :: vs, [], _ => rfl
  | v :: vs, y :: ys, h => by
    have := total_trace (vs := vs) (y := ys) (by simpa using h)
    simp only [trace, preC, total_add, this]; simp [total]

theorem add_length_le (y : List A) (p : Cut A) : (add y p).2.length ≤ p.2.length + 1 := by
  rcases y with _ | ⟨a, y⟩
  · simp [add]
  by_cases hp : Starts p
  · obtain ⟨E, z, zs, rfl⟩ := hp; simp [add_starts]
  · rw [add_new _ _ hp]; simp

theorem trace_length_le : ∀ (vs y : Tup A), (trace vs y).2.length ≤ y.length
  | [], _ => by simp [trace]
  | v :: vs, [] => by simp [trace]
  | v :: vs, y :: ys => by
    have h1 := add_length_le y (trace vs ys)
    have h2 := trace_length_le vs ys
    simp only [trace, preC, List.length_cons]; omega

/-- The sort of a node, as in Section 3.2: the nonterminal, the set of empty components,
the set of joined places and the type of the trace. -/
abbrev Sort' (N T : Type*) := N × List Bool × List Bool × List T

def sortOf (τ : Typing A T) (X : N) (vs y : Tup A) : Sort' N T :=
  (X, mask y, joins vs y, typ τ (trace vs y).2)

/-- The node with yield y and words vs around has sort σ. Its yield is not empty. -/
structure Node (G : Grammar A N) (τ : Typing A T) (σ : Sort' N T) (vs y : Tup A) : Prop where
  ctx : Ctx G σ.1 vs
  der : Der G σ.1 y
  sort : sortOf τ σ.1 vs y = σ
  ne : (trace vs y).2 ≠ []

theorem Node.len {σ : Sort' N T} {vs y : Tup A} (h : Node G τ σ vs y) :
    vs.length = y.length + 1 := by rw [h.ctx.length, h.der.length]

/-- All traces of a sort lie in one class. -/
theorem sort_class {f h : ℕ} (hF : ∀ X, G.fan X ≤ f) (hfh : f ≤ h)
    (hS : ∀ k, 0 < k → k ≤ h → SubD τ (lang G) k) {σ : Sort' N T} {vs y ws z : Tup A}
    (h1 : Node G τ σ vs y) (h2 : Node G τ σ ws z) :
    TEq τ (lang G) (trace vs y).2 (trace ws z).2 := by
  have e := h1.sort.trans h2.sort.symm
  simp only [sortOf, Prod.mk.injEq, true_and] at e
  obtain ⟨em, ej, et⟩ := e
  have hzl : vs.length = z.length + 1 := by rw [h1.len, mask_len em]
  have e4 : (trace vs z).2 = (trace ws z).2 := by
    refine trace_joins (by rw [h2.len, hzl]) ?_
    rw [← ej, joins_mask vs em]
  have hw := trace_wf vs y
  refine teq_of_shared hS ((trace_length_le vs y).trans ?_) hw.ne (trace_wf ws z).ne et hw.len
    hw.inner ?_ ?_
  · rw [h1.der.length]; exact (hF _).trans hfh
  · rw [fill_trace h1.len]; exact h1.ctx.accepts h1.der
  · rw [trace_fst vs em, ← e4, fill_trace hzl]; exact h1.ctx.accepts h2.der

/-- A representative x of a sort with a context D that accepts it. -/
structure Name (G : Grammar A N) (τ : Typing A T) (σ : Sort' N T) (ℓ : ℕ) (x D : Tup A) : Prop where
  acc : fill D x ∈ lang G
  short : total x ≤ ℓ
  short' : total D ≤ ℓ
  len : D.length = x.length + 1
  inner : Inner D
  pos : ∀ u ∈ x, u ≠ []
  equiv : ∀ vs y, Node G τ σ vs y → TEq τ (lang G) x (trace vs y).2
  root : σ.1 = G.start → D = [[], []]

/-- Corollary 3.6. If every nonterminal has short words around, then every sort has a
short name and a short context for it. -/
theorem exists_name {B : ℕ → ℕ} (hB : Completes τ (lang G) B) {f h : ℕ} (hF : ∀ X, G.fan X ≤ f)
    (hfh : f ≤ h) (hS : ∀ k, 0 < k → k ≤ h → SubD τ (lang G) k) {C : ℕ}
    (hC : ∀ X vs, Ctx G X vs → ∃ us, Ctx G X us ∧ total us ≤ C)
    {σ : Sort' N T} {vs y : Tup A} (hn : Node G τ σ vs y) :
    let ℓ₁ := B (C + 2*f) + f
    ∃ x D, Name G τ σ (ℓ₁ + B (ℓ₁ + f + 1)) x D := by
  intro ℓ₁
  have hyl := hn.der.length
  have hyf : y.length ≤ f := by rw [hyl]; exact hF _
  obtain ⟨us, hus, husC⟩ := hC _ _ hn.ctx
  obtain ⟨y', e1, e2, e3⟩ := short_yield_equiv hB hS (us := us) (y := y)
    (by rw [hus.length, hyl]) (hyf.trans hfh) (hus.accepts hn.der)
  have hy'l : y'.length = y.length := typ_len e1
  let x := (trace vs y').2
  have hxl : x.length ≤ f := (trace_length_le vs y').trans (by omega)
  have hx1 : total x ≤ ℓ₁ := by
    rw [show total x = total y' from total_trace (by rw [hy'l]; exact hn.len)]
    have := hB.1 (show total us + 2*y.length ≤ C + 2*f by omega)
    omega
  have hmsk : mask y = mask y' := (mask_of_typ e1).symm
  have hAl : Alike (trace vs y) (trace vs y') := trace_alike rfl hmsk
  have hxz : TEq τ (lang G) x (trace vs y).2 := by
    refine ⟨trace_typ rfl e1, fun D hD _ => ?_⟩
    obtain ⟨w, w1, w2, w3⟩ := trace_place hn.len hmsk D (by rw [hD, hAl.2])
    rw [← w2, ← w3]
    exact (e3 w w1).symm
  have hw := trace_wf vs y
  have hwx := trace_wf vs y'
  have heq : ∀ ws z, Node G τ σ ws z → TEq τ (lang G) x (trace ws z).2 := fun ws z hz =>
    hxz.trans (sort_class hF hfh hS hn hz)
  by_cases hst : σ.1 = G.start
  · -- a sort of the start symbol: its yields are sentences
    obtain ⟨w, hw1⟩ : ∃ w, y = [w] := by
      rw [hst, G.start_fan] at hyl; exact List.length_eq_one_iff.mp hyl
    subst hw1
    have hwne : w ≠ [] := by
      intro h0
      apply hn.ne
      rw [h0]
      have hv2 := hn.len
      obtain ⟨u, v, huv⟩ := List.length_eq_two.mp hv2
      rw [huv]; simp [trace, preC, add]
    have ht : (trace vs [w]).2 = [w] := by
      obtain ⟨u, v, huv⟩ := List.length_eq_two.mp hn.len
      obtain ⟨a, w', rfl⟩ := List.exists_cons_of_ne_nil hwne
      rw [huv]; simp [trace, preC, add]
    rw [ht] at hxz
    have hx1' : x.length = 1 := typ_len hxz.1
    refine ⟨x, [[], []], ?_, by omega, by simp [total], by rw [hx1']; rfl, ?_, hwx.ne, heq,
      fun _ => rfl⟩
    · refine (hxz.2 _ (by rw [hx1']; rfl) (by intro u hu; simp at hu)).mpr ?_
      have := hn.der
      rw [hst] at this
      simpa [fill] using this
    · intro u hu; simp at hu
  have hacc : fill (trace vs y).1 x ∈ lang G := by
    refine (hxz.2 _ (by rw [hw.len, hAl.2]) hw.inner).mpr ?_
    rw [fill_trace hn.len]; exact hn.ctx.accepts hn.der
  obtain ⟨D, d1, d2, d3⟩ := short_context hB (by rw [hw.len, hAl.2]) hacc
  refine ⟨x, D, d2, by omega, d3.trans ?_, by rw [mask_len d1, hw.len, hAl.2],
    inner_of_mask d1.symm hw.inner, hwx.ne, heq, fun h => (hst h).elim⟩
  have := hB.1 (show total x + x.length + 1 ≤ ℓ₁ + f + 1 by omega)
  omega

end P13.General
