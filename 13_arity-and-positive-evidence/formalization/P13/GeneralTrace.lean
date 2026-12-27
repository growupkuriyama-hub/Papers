import P13.GeneralExchange

/-! Section 3.2 for arbitrary MCFGs: traces. The trace of a tuple y between
the words v deletes the empty components and joins those that have no letter
between them. -/
namespace P13.General

open Finset

variable {A T : Type*} [Monoid T]

/-- Words around and components: the first list has one more entry. -/
abbrev Cut (A : Type*) := Tup A × Tup A

/-- Put a word outside in front. -/
def preC (w : List A) (p : Cut A) : Cut A := (pre w p.1, p.2)

/-- Put a word inside in front, and join it to a component that starts there. -/
def add : List A → Cut A → Cut A
  | [], p => p
  | a :: y, ([] :: E, z :: zs) => ([] :: E, (a :: y ++ z) :: zs)
  | a :: y, (E, zs) => ([] :: E, (a :: y) :: zs)

/-- The trace, with the words around it. -/
def trace : Tup A → Tup A → Cut A
  | v :: vs, y :: ys => preC v (add y (trace vs ys))
  | v :: _, [] => ([v], [])
  | [], _ => ([[]], [])

structure WF (p : Cut A) : Prop where
  len : p.1.length = p.2.length + 1
  ne : ∀ x ∈ p.2, x ≠ []
  inner : Inner p.1

theorem inner_pre {w : List A} {E : Tup A} (h : Inner E) : Inner (pre w E) := by
  cases E with
  | nil => intro x hx; simp [pre] at hx
  | cons e E => exact h

theorem WF.preC {p : Cut A} (h : WF p) (w : List A) : WF (preC w p) := by
  refine ⟨?_, h.ne, inner_pre h.inner⟩
  have : p.1 ≠ [] := by intro e; have := h.len; simp [e] at this
  simp only [General.preC, pre_length _ this, h.len]

/-- The case in which a component starts at the beginning. -/
def Starts (p : Cut A) : Prop := ∃ E z zs, p = ([] :: E, z :: zs)

theorem add_starts (a : A) (y : List A) {E : Tup A} {z : List A} {zs : Tup A} :
    add (a :: y) ([] :: E, z :: zs) = ([] :: E, (a :: y ++ z) :: zs) := rfl

theorem add_new (a : A) (y : List A) {p : Cut A} (h : ¬ Starts p) :
    add (a :: y) p = ([] :: p.1, (a :: y) :: p.2) := by
  obtain ⟨E, zs⟩ := p
  rcases E with _ | ⟨_ | ⟨b, e⟩, E⟩
  · rfl
  · rcases zs with _ | ⟨z, zs⟩
    · rfl
    · exact (h ⟨_, _, _, rfl⟩).elim
  · rfl

theorem starts_add {y : List A} (hy : y ≠ []) (p : Cut A) : Starts (add y p) := by
  obtain ⟨a, y, rfl⟩ := List.exists_cons_of_ne_nil hy
  by_cases h : Starts p
  · obtain ⟨E, z, zs, rfl⟩ := h; exact ⟨_, _, _, rfl⟩
  · rw [add_new a y h]; exact ⟨_, _, _, rfl⟩

theorem not_starts_pre {w : List A} (hw : w ≠ []) (p : Cut A) : ¬ Starts (preC w p) := by
  rintro ⟨E, z, zs, h⟩
  have h := congrArg Prod.fst h
  rcases p with ⟨_ | ⟨e, E'⟩, _⟩
  · simp [preC, pre, hw] at h
  · simp [preC, pre, hw] at h

theorem add_append (u v : List A) (p : Cut A) : add (u ++ v) p = add u (add v p) := by
  cases u with
  | nil => rfl
  | cons a u =>
    cases v with
    | nil => simp [add]
    | cons b v =>
      obtain ⟨E, z, zs, h⟩ := starts_add (List.cons_ne_nil b v) p
      by_cases hp : Starts p
      · obtain ⟨E', z', zs', rfl⟩ := hp
        simp [add]
      · rw [List.cons_append, add_new _ _ hp, add_new b v hp, add_starts]; simp

theorem preC_nil {p : Cut A} (h : p.1 ≠ []) : preC [] p = p := by
  obtain ⟨_ | ⟨e, E⟩, zs⟩ := p
  · exact (h rfl).elim
  · rfl

theorem preC_append (u v : List A) (p : Cut A) : preC (u ++ v) p = preC u (preC v p) := by
  obtain ⟨_ | ⟨e, E⟩, zs⟩ := p <;> simp [preC, pre]

theorem WF.add {p : Cut A} (h : WF p) (y : List A) : WF (add y p) := by
  rcases y with _ | ⟨a, y⟩
  · exact h
  by_cases hp : Starts p
  · obtain ⟨E, z, zs, rfl⟩ := hp
    refine ⟨h.len, ?_, h.inner⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · exact h.ne x (List.mem_cons_of_mem _ hx)
  · rw [add_new _ _ hp]
    refine ⟨by simp [h.len], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact h.ne x hx
    · -- the first word of p is nonempty unless there is no component in p
      intro x hx
      obtain ⟨E, zs⟩ := p
      simp only [List.tail_cons] at hx
      rcases E with _ | ⟨e, E⟩
      · simp at hx
      · rcases zs with _ | ⟨z, zs⟩
        · have : E = [] := by simpa using h.len
          simp [this] at hx
        · have hE : E ≠ [] := by intro e'; have := h.len; simp [e'] at this
          rw [List.dropLast_cons_of_ne_nil hE] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rintro rfl
            exact hp ⟨_, _, _, rfl⟩
          · exact h.inner x hx

theorem trace_wf : ∀ vs y : Tup A, WF (trace vs y)
  | v :: vs, y :: ys => ((trace_wf vs ys).add y).preC v
  | v :: _, [] => ⟨rfl, by simp [trace], by intro x hx; simp [trace] at hx⟩
  | [], _ => ⟨rfl, by simp [trace], by intro x hx; simp [trace] at hx⟩

theorem WF.ne_nil {p : Cut A} (h : WF p) : p.1 ≠ [] := by
  intro e; have := h.len; simp [e] at this

theorem fill_add {p : Cut A} (h : p.1 ≠ []) (y : List A) :
    fill (add y p).1 (add y p).2 = y ++ fill p.1 p.2 := by
  rcases y with _ | ⟨a, y⟩
  · rfl
  by_cases hp : Starts p
  · obtain ⟨E, z, zs, rfl⟩ := hp; simp [add_starts, fill]
  · rw [add_new _ _ hp]; simp [fill]

theorem fill_trace : ∀ {vs y : Tup A}, vs.length = y.length + 1 →
    fill (trace vs y).1 (trace vs y).2 = fill vs y
  | v :: vs, y :: ys, h => by
    have ih := fill_trace (vs := vs) (y := ys) (by simpa using h)
    have h0 := (trace_wf vs ys).ne_nil
    have h1 := ((trace_wf vs ys).add y).ne_nil
    simp only [trace, preC, fill_pre _ h1, fill_add h0, ih, fill]
    simp
  | v :: _, [], _ => rfl
  | [], _, h => by simp at h

/-! ### The shape depends only on emptiness -/

def mask (y : Tup A) : List Bool := y.map List.isEmpty

/-- The same words around up to emptiness, and as many components. -/
def Alike (p q : Cut A) : Prop := mask p.1 = mask q.1 ∧ p.2.length = q.2.length

theorem Alike.starts {p q : Cut A} (h : Alike p q) (hp : Starts p) : Starts q := by
  obtain ⟨E, z, zs, rfl⟩ := hp
  obtain ⟨F, us⟩ := q
  obtain ⟨h1, h2⟩ := h
  rcases F with _ | ⟨_ | ⟨b, e⟩, F⟩
  · simp [mask] at h1
  · rcases us with _ | ⟨u, us⟩
    · simp at h2
    · exact ⟨_, _, _, rfl⟩
  · simp [mask] at h1

theorem Alike.symm {p q : Cut A} (h : Alike p q) : Alike q p := ⟨h.1.symm, h.2.symm⟩

theorem Alike.preC {p q : Cut A} (h : Alike p q) {v w : List A} (hv : v.isEmpty = w.isEmpty) :
    Alike (preC v p) (preC w q) := by
  refine ⟨?_, h.2⟩
  have h1 := h.1
  rcases hp : p.1 with _ | ⟨e, E⟩ <;> rcases hq : q.1 with _ | ⟨e', E'⟩ <;>
    simp_all [mask, General.preC, pre]
  cases v <;> cases w <;> simp_all

theorem Alike.add {p q : Cut A} (h : Alike p q) {y z : List A} (hy : y.isEmpty = z.isEmpty) :
    Alike (add y p) (add z q) := by
  rcases y with _ | ⟨a, y⟩ <;> rcases z with _ | ⟨b, z⟩
  · exact h
  · simp at hy
  · simp at hy
  by_cases hp : Starts p
  · have hq := h.starts hp
    obtain ⟨E, x, xs, rfl⟩ := hp
    obtain ⟨E', x', xs', rfl⟩ := hq
    exact ⟨h.1, h.2⟩
  · have hq : ¬ Starts q := fun hq => hp (h.symm.starts hq)
    rw [add_new _ _ hp, add_new _ _ hq]
    refine ⟨?_, by simp [h.2]⟩
    have := h.1
    simp only [mask, List.map_cons] at this ⊢
    rw [this]

theorem trace_alike : ∀ {vs ws y z : Tup A}, mask vs = mask ws → mask y = mask z →
    Alike (trace vs y) (trace ws z)
  | v :: vs, w :: ws, y :: ys, z :: zs, h, h' => by
    simp only [mask, List.map_cons, List.cons.injEq] at h h'
    exact ((trace_alike (vs := vs) (ws := ws) h.2 h'.2).add h'.1).preC h.1
  | v :: vs, w :: ws, [], [], h, _ => by
    simp only [mask, List.map_cons, List.cons.injEq] at h
    exact ⟨by simp [trace, mask, h.1], rfl⟩
  | [], [], _, _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, _, h, _ => by simp [mask] at h
  | _ :: _, [], _, _, h, _ => by simp [mask] at h
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp [mask] at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp [mask] at h

theorem add_snd {p q : Cut A} (h : Alike p q) (h' : p.2 = q.2) (y : List A) :
    (add y p).2 = (add y q).2 := by
  rcases y with _ | ⟨a, y⟩
  · exact h'
  by_cases hp : Starts p
  · have hq := h.starts hp
    obtain ⟨E, x, xs, rfl⟩ := hp
    obtain ⟨E', x', xs', rfl⟩ := hq
    simp only at h'
    simp only [add_starts, h', List.cons.inj h']
  · have hq : ¬ Starts q := fun hq => hp (h.symm.starts hq)
    rw [add_new _ _ hp, add_new _ _ hq, h']

/-- The components of a trace depend on the words around only through their emptiness. -/
theorem trace_snd : ∀ {vs ws : Tup A} (y : Tup A), mask vs = mask ws →
    (trace vs y).2 = (trace ws y).2
  | v :: vs, w :: ws, y :: ys, h => by
    simp only [mask, List.map_cons, List.cons.injEq] at h
    exact add_snd (trace_alike h.2 rfl) (trace_snd ys h.2) y
  | v :: vs, w :: ws, [], _ => rfl
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [mask] at h
  | _ :: _, [], _, h => by simp [mask] at h

theorem add_fst {p q : Cut A} (h : Alike p q) (h' : p.1 = q.1) {y z : List A}
    (hy : y.isEmpty = z.isEmpty) : (add y p).1 = (add z q).1 := by
  rcases y with _ | ⟨a, y⟩ <;> rcases z with _ | ⟨b, z⟩
  · exact h'
  · simp at hy
  · simp at hy
  by_cases hp : Starts p
  · have hq := h.starts hp
    obtain ⟨E, x, xs, rfl⟩ := hp
    obtain ⟨E', x', xs', rfl⟩ := hq
    exact h'
  · have hq : ¬ Starts q := fun hq => hp (h.symm.starts hq)
    rw [add_new _ _ hp, add_new _ _ hq, h']

/-- The words around a trace depend on the tuple only through emptiness. -/
theorem trace_fst : ∀ (vs : Tup A) {y z : Tup A}, mask y = mask z → (trace vs y).1 = (trace vs z).1
  | v :: vs, y :: ys, z :: zs, h => by
    simp only [mask, List.map_cons, List.cons.injEq] at h
    simp only [trace, preC, add_fst (trace_alike rfl h.2) (trace_fst vs h.2) h.1]
  | v :: vs, [], [], _ => rfl
  | [], _, _, _ => rfl
  | _ :: _, [], _ :: _, h => by simp [mask] at h
  | _ :: _, _ :: _, [], h => by simp [mask] at h

/-! ### Types -/

variable (τ : Typing A T)

def typ (y : Tup A) : List T := y.map τ.ty

variable {τ}

theorem mask_of_typ {y z : Tup A} (h : typ τ y = typ τ z) : mask y = mask z := by
  induction y generalizing z with
  | nil => cases z with
    | nil => rfl
    | cons z zs => simp [typ] at h
  | cons y ys ih => cases z with
    | nil => simp [typ] at h
    | cons z zs =>
      simp only [typ, List.map_cons, List.cons.injEq] at h
      simp only [mask, List.map_cons, List.cons.injEq]
      refine ⟨?_, ih h.2⟩
      have h1 := h.1
      cases y with
      | nil =>
        have : z = [] := τ.one z (by rw [← h1, τ.nil])
        rw [this]
      | cons a y => cases z with
        | nil => exact absurd (τ.one _ (by rw [h1, τ.nil])) (List.cons_ne_nil a y)
        | cons b z => rfl

theorem add_typ {p q : Cut A} (h : Alike p q) (h' : typ τ p.2 = typ τ q.2) {y z : List A}
    (hy : τ.ty y = τ.ty z) : typ τ (add y p).2 = typ τ (add z q).2 := by
  have he : y.isEmpty = z.isEmpty := by
    have := mask_of_typ (τ := τ) (y := [y]) (z := [z]) (by simp [typ, hy])
    simpa [mask] using this
  rcases y with _ | ⟨a, y⟩ <;> rcases z with _ | ⟨b, z⟩
  · exact h'
  · simp at he
  · simp at he
  by_cases hp : Starts p
  · have hq := h.starts hp
    obtain ⟨E, x, xs, rfl⟩ := hp
    obtain ⟨E', x', xs', rfl⟩ := hq
    simp only [typ, List.map_cons, List.cons.injEq] at h'
    simp only [add_starts, typ, List.map_cons, List.cons.injEq, τ.app, hy, h'.1, h'.2, and_self]
  · have hq : ¬ Starts q := fun hq => hp (h.symm.starts hq)
    rw [add_new _ _ hp, add_new _ _ hq]
    simp only [typ, List.map_cons] at h' ⊢
    rw [hy, h']

theorem trace_typ : ∀ {vs ws y z : Tup A}, mask vs = mask ws → typ τ y = typ τ z →
    typ τ (trace vs y).2 = typ τ (trace ws z).2
  | v :: vs, w :: ws, y :: ys, z :: zs, h, h' => by
    simp only [mask, List.map_cons, List.cons.injEq] at h
    simp only [typ, List.map_cons, List.cons.injEq] at h'
    exact add_typ (trace_alike h.2 (mask_of_typ h'.2)) (trace_typ h.2 h'.2) h'.1
  | v :: vs, w :: ws, [], [], _, _ => rfl
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp [mask] at h
  | _ :: _, [], _, _, h, _ => by simp [mask] at h
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp [typ] at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp [typ] at h

/-! ### Contexts of traces are fillings of tuples -/

theorem mask_len {y z : Tup A} (h : mask y = mask z) : y.length = z.length := by
  simpa [mask] using congrArg List.length h

/-- Any words around the traces of y and z come from words around y and z. -/
theorem trace_place : ∀ {vs y z : Tup A}, vs.length = y.length + 1 → mask y = mask z →
    ∀ D : Tup A, D.length = (trace vs y).2.length + 1 → ∃ w : Tup A, w.length = y.length + 1 ∧
      fill w y = fill D (trace vs y).2 ∧ fill w z = fill D (trace vs z).2
  | [], _, _, h, _, _, _ => by simp at h
  | v :: vs, [], [], _, _, D, hD => ⟨D, hD, rfl, rfl⟩
  | v :: vs, [], _ :: _, _, h, _, _ => by simp [mask] at h
  | v :: vs, _ :: _, [], _, h, _, _ => by simp [mask] at h
  | v :: vs, y :: ys, z :: zs, hl, h, D, hD => by
    simp only [mask, List.map_cons, List.cons.injEq] at h
    have hA : Alike (trace vs ys) (trace vs zs) := trace_alike rfl h.2
    have ih := trace_place (vs := vs) (y := ys) (z := zs) (by simpa using hl) h.2
    simp only [trace, preC] at hD ⊢
    rcases y with _ | ⟨a, y⟩ <;> rcases z with _ | ⟨b, z⟩
    · obtain ⟨w, h1, h2, h3⟩ := ih D hD
      exact ⟨[] :: w, by simp [h1], by simpa [fill, add] using h2, by simpa [fill, add] using h3⟩
    · simp at h
    · simp at h
    obtain ⟨d, D, rfl⟩ : ∃ d D', D = d :: D' := by
      cases D with
      | nil => simp at hD
      | cons d D => exact ⟨d, D, rfl⟩
    by_cases hp : Starts (trace vs ys)
    · have hq := hA.starts hp
      obtain ⟨E, x, xs, hx⟩ := hp
      obtain ⟨E', x', xs', hx'⟩ := hq
      rw [hx, add_starts] at hD
      obtain ⟨w, h1, h2, h3⟩ := ih ([] :: D) (by rw [hx]; simpa using hD)
      refine ⟨d :: w, by simp [h1], ?_, ?_⟩
      · rw [hx] at h2 ⊢; simp only [add_starts, fill, h2]; simp
      · rw [hx'] at h3 ⊢; simp only [add_starts, fill, h3]; simp
    · have hq : ¬ Starts (trace vs zs) := fun hq => hp (hA.symm.starts hq)
      rw [add_new _ _ hp] at hD
      obtain ⟨w, h1, h2, h3⟩ := ih D (by simpa using hD)
      refine ⟨d :: w, by simp [h1], ?_, ?_⟩
      · rw [add_new _ _ hp]; simp only [fill, h2]
      · rw [add_new _ _ hq]; simp only [fill, h3]

end P13.General
