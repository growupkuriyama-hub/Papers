import P13.GeneralTemplate

/-! The joined places of a trace. A trace depends on the words around a node only
through the joined places, and a rule, the empty components of its children and the joined
places of its head determine the joined places of the children. -/
namespace P13.General

open Finset

variable {A N : Type*}

def startsB : Cut A → Bool
  | ([] :: _, _ :: _) => true
  | _ => false

theorem startsB_iff (p : Cut A) : startsB p = true ↔ Starts p := by
  constructor
  · intro h
    obtain ⟨_ | ⟨_ | ⟨a, e⟩, E⟩, _ | ⟨z, zs⟩⟩ := p <;> simp [startsB] at h
    exact ⟨_, _, _, rfl⟩
  · rintro ⟨E, z, zs, rfl⟩; rfl

/-- For each nonempty component: is it joined to the next one? -/
def joins : Tup A → Tup A → List Bool
  | _ :: vs, y :: ys => if y.isEmpty then joins vs ys else startsB (trace vs ys) :: joins vs ys
  | _, _ => []

theorem joins_length_le : ∀ vs y : Tup A, (joins vs y).length ≤ y.length
  | [], _ => by simp [joins]
  | _ :: _, [] => by simp [joins]
  | v :: vs, y :: ys => by
    have := joins_length_le vs ys
    simp only [joins]; split_ifs <;> simp <;> omega

theorem startsB_alike {p q : Cut A} (h : Alike p q) : startsB p = startsB q := by
  rw [Bool.eq_iff_iff, startsB_iff, startsB_iff]
  exact ⟨h.starts, h.symm.starts⟩

theorem joins_mask : ∀ (vs : Tup A) {y z : Tup A}, mask y = mask z → joins vs y = joins vs z
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => by simp [mask] at h
  | _ :: _, _ :: _, [], h => by simp [mask] at h
  | v :: vs, y :: ys, z :: zs, h => by
    simp only [mask, List.map_cons, List.cons.injEq] at h
    simp only [joins, h.1, joins_mask vs h.2, startsB_alike (trace_alike (vs := vs) rfl h.2)]

theorem add_snd' {p q : Cut A} (h : Starts p ↔ Starts q) (h' : p.2 = q.2) (y : List A) :
    (add y p).2 = (add y q).2 := by
  rcases y with _ | ⟨a, y⟩
  · exact h'
  by_cases hp : Starts p
  · have hq := h.mp hp
    obtain ⟨E, x, xs, rfl⟩ := hp
    obtain ⟨E', x', xs', rfl⟩ := hq
    simp only at h'
    simp only [add_starts, h', List.cons.inj h']
  · rw [add_new _ _ hp, add_new _ _ fun hq => hp (h.mpr hq), h']

/-- The trace depends on the words around only through the joined places. -/
theorem trace_joins : ∀ {vs ws y : Tup A}, vs.length = ws.length → joins vs y = joins ws y →
    (trace vs y).2 = (trace ws y).2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _ => rfl
  | v :: vs, w :: ws, y :: ys, hl, h => by
    have hl : vs.length = ws.length := by simpa using hl
    simp only [joins] at h
    change (add y (trace vs ys)).2 = (add y (trace ws ys)).2
    rcases y with _ | ⟨a, y⟩
    · exact trace_joins hl (by simpa using h)
    · simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.cons.injEq] at h
      refine add_snd' ?_ (trace_joins hl h.2) _
      rw [← startsB_iff, ← startsB_iff, h.1]

/-- A child can only start where the head starts. -/
theorem child_starts {R i : ℕ} (hi : i ≠ R) (ζ : ℕ → Tup A) (l : List (Sym A))
    (h : Starts (scanC i ζ l)) : Starts (scanP R ζ l) := by
  obtain ⟨ρ, hρ⟩ := exists_template R ζ l
  exact (hρ ζ fun _ _ => rfl).child i hi h

/-- After every letter and every nonempty component of a child, the head goes on in
one sentence if and only if it goes on in the other. -/
def Agree (R : ℕ) (ζ ζ' : ℕ → Tup A) : List (Sym A) → Prop
  | [] => True
  | Sum.inl _ :: l => (Starts (scanP R ζ l) ↔ Starts (scanP R ζ' l)) ∧ Agree R ζ ζ' l
  | Sum.inr p :: l => (p.1 ≠ R → comp (ζ p.1) p.2 ≠ [] →
      (Starts (scanP R ζ l) ↔ Starts (scanP R ζ' l))) ∧ Agree R ζ ζ' l

theorem starts_agree {R i : ℕ} (hi : i ≠ R) {ζ ζ' : ℕ → Tup A} (hz : ∀ j ≠ R, ζ j = ζ' j) :
    ∀ l : List (Sym A), (Starts (scanP R ζ l) ↔ Starts (scanP R ζ' l)) →
      (Starts (scanC i ζ l) ↔ Starts (scanC i ζ' l))
  | [], _ => by simp [scanC]
  | Sum.inl a :: l, _ => by
    simp only [scanC]
    exact ⟨fun h => (not_starts_pre (by simp) _ h).elim, fun h => (not_starts_pre (by simp) _ h).elim⟩
  | Sum.inr p :: l, h => by
    by_cases hp : p.1 = R
    · have hpi : ¬ p.1 = i := fun e => hi (e.symm.trans hp)
      simp only [scanC, scanP, hp, if_true, show ¬ R = i from fun e => hi e.symm, if_false] at h ⊢
      by_cases h1 : comp (ζ R) p.2 = [] <;> by_cases h2 : comp (ζ' R) p.2 = []
      · rw [h1, h2, preC_nil (scanP_wf _ _ _).ne_nil, preC_nil (scanP_wf _ _ _).ne_nil] at h
        rw [h1, h2, preC_nil (scanC_wf _ _ _).ne_nil, preC_nil (scanC_wf _ _ _).ne_nil]
        exact starts_agree hi hz l h
      · rw [h1, preC_nil (scanP_wf _ _ _).ne_nil] at h
        rw [h1, preC_nil (scanC_wf _ _ _).ne_nil]
        exact ⟨fun hc => (not_starts_pre h2 _ (h.mp (child_starts hi ζ l hc))).elim,
          fun hc => (not_starts_pre h2 _ hc).elim⟩
      · rw [h2, preC_nil (scanP_wf _ _ _).ne_nil] at h
        rw [h2, preC_nil (scanC_wf _ _ _).ne_nil]
        exact ⟨fun hc => (not_starts_pre h1 _ hc).elim,
          fun hc => (not_starts_pre h1 _ (h.mpr (child_starts hi ζ' l hc))).elim⟩
      · exact ⟨fun hc => (not_starts_pre h1 _ hc).elim, fun hc => (not_starts_pre h2 _ hc).elim⟩
    · have e := hz p.1 hp
      simp only [scanP, hp, if_false, ← e] at h
      simp only [scanC, ← e]
      by_cases hc : comp (ζ p.1) p.2 = []
      · rw [hc] at h ⊢
        simp only [add] at h ⊢
        split_ifs
        · exact starts_agree hi hz l h
        · rw [preC_nil (scanC_wf _ _ _).ne_nil, preC_nil (scanC_wf _ _ _).ne_nil]
          exact starts_agree hi hz l h
      · split_ifs
        · exact ⟨fun _ => starts_add hc _, fun _ => starts_add hc _⟩
        · exact ⟨fun h => (not_starts_pre hc _ h).elim, fun h => (not_starts_pre hc _ h).elim⟩

theorem scanC_agree {R i : ℕ} (hi : i ≠ R) {ζ ζ' : ℕ → Tup A} (hz : ∀ j ≠ R, ζ j = ζ' j) :
    ∀ l : List (Sym A), Agree R ζ ζ' l → (scanC i ζ l).2 = (scanC i ζ' l).2
  | [], _ => rfl
  | Sum.inl a :: l, h => scanC_agree hi hz l h.2
  | Sum.inr p :: l, h => by
    have ih := scanC_agree hi hz l h.2
    by_cases hp : p.1 = i
    · have hpR : p.1 ≠ R := by rw [hp]; exact hi
      simp only [scanC, hp, if_true, ← hz i hi]
      by_cases hc : comp (ζ i) p.2 = []
      · rw [hc]; exact ih
      · exact add_snd' (starts_agree hi hz l (h.1 hpR (by rw [hp]; exact hc))) ih _
    · simp only [scanC, hp, if_false]; exact ih

theorem agree_row {R : ℕ} {ζ ζ' : ℕ → Tup A} (hz : ∀ j ≠ R, ζ j = ζ' j) {m : List (Sym A)}
    (hm : Agree R ζ ζ' m) : ∀ row : List (Sym A), (∀ p ∈ vars row, p.1 ≠ R) →
    (spell ζ row ≠ [] → (Starts (scanP R ζ m) ↔ Starts (scanP R ζ' m))) → Agree R ζ ζ' (row ++ m)
  | [], _, _ => hm
  | x :: row, hR, h => by
    have hR' : ∀ p ∈ vars row, p.1 ≠ R := by
      intro p hp; apply hR; rcases x with a | q <;> simp [vars, hp]
    have hsub : spell ζ row ≠ [] → spell ζ (x :: row) ≠ [] := by
      intro h0; rcases x with a | q <;> simp [spell, h0]
    have ih := agree_row hz hm row hR' fun h0 => h (hsub h0)
    have hs : spell ζ row = spell ζ' row := spell_congr fun p hp => hz _ (hR' p hp)
    have key : spell ζ (x :: row) ≠ [] →
        (Starts (scanP R ζ (row ++ m)) ↔ Starts (scanP R ζ' (row ++ m))) := by
      intro h0
      rw [scanP_append ζ m row hR', scanP_append ζ' m row hR', ← hs]
      by_cases h1 : spell ζ row = []
      · rw [h1]; exact h h0
      · exact ⟨fun _ => starts_add h1 _, fun _ => starts_add h1 _⟩
    rcases x with a | p
    · exact ⟨key (by simp [spell]), ih⟩
    · exact ⟨fun _ hc => key (by simp [spell, hc]), ih⟩

theorem agree_join {R : ℕ} {ζ ζ' : ℕ → Tup A} (hz : ∀ j ≠ R, ζ j = ζ' j)
    (rows : List (List (Sym A))) : ∀ g, (ζ R).length = g + rows.length + 1 →
    (ζ' R).length = g + rows.length + 1 → (∀ p ∈ vars rows.flatten, p.1 ≠ R) →
    joins ((ζ R).drop g) (rows.map (spell ζ)) = joins ((ζ' R).drop g) (rows.map (spell ζ)) →
    Agree R ζ ζ' (join R g rows) := by
  induction rows with
  | nil => intro g _ _ _ _; exact ⟨fun h => (h rfl).elim, trivial⟩
  | cons row rows ih =>
    intro g h h' hR hj
    simp only [List.flatten_cons, vars_append, List.mem_append] at hR
    simp only [List.length_cons] at h h'
    have hR2 : ∀ p ∈ vars rows.flatten, p.1 ≠ R := fun p hp => hR p (Or.inr hp)
    rw [comp_drop _ _ (by omega), comp_drop (ζ' R) _ (by omega)] at hj
    simp only [List.map_cons, joins] at hj
    have hsame : rows.map (spell ζ) = rows.map (spell ζ') := by
      refine List.map_congr_left fun r hr => spell_congr fun p hp => hz _ (hR2 p ?_)
      obtain ⟨a, b, hab⟩ := List.append_of_mem hr
      rw [hab]; simp [vars_append, hp]
    have t1 := trace_join R ζ rows (g+1) (by omega) hR2
    have t2 := trace_join R ζ' rows (g+1) (by omega) hR2
    rw [← hsame] at t2
    refine ⟨fun h => (h rfl).elim, ?_⟩
    by_cases h0 : spell ζ row = []
    · rw [h0] at hj
      simp only [List.isEmpty_nil, if_true] at hj
      exact agree_row hz (ih (g+1) (by omega) (by omega) hR2 hj) row (fun p hp => hR p (Or.inl hp))
        fun h => (h h0).elim
    · have he : (spell ζ row).isEmpty = false := by simpa using h0
      rw [he] at hj
      simp only [Bool.false_eq_true, if_false, List.cons.injEq] at hj
      refine agree_row hz (ih (g+1) (by omega) (by omega) hR2 hj.2) row
        (fun p hp => hR p (Or.inl hp)) fun _ => ?_
      rw [← t1, ← t2, ← startsB_iff, ← startsB_iff, hj.1]

end P13.General
