import P13.GeneralExchange
import P13.GeneralHeight

/-! Words with marked letters. The grammar is lifted to marked letters; the mark
of a letter does not matter for the derivations. A mark begins a new block, and
the signature of a word lists the letters that begin blocks and the types between
them. It decides which partial words fit. -/
namespace P13.General

open Finset

variable {A N T : Type*} [Monoid T]

abbrev Mk (A : Type*) := A × Bool

def er (w : List (Mk A)) : List A := w.map Prod.fst
def erT (y : Tup (Mk A)) : Tup A := y.map er
def erS : Sym (Mk A) → Sym A := Sum.map Prod.fst id
def erR (r : Rule (Mk A) N) : Rule A N := ⟨r.rank, r.child, r.body.map (List.map erS)⟩

@[simp] theorem er_nil : er ([] : List (Mk A)) = [] := rfl

@[simp] theorem er_append (u v : List (Mk A)) : er (u ++ v) = er u ++ er v := List.map_append

theorem vars_er (l : List (Sym (Mk A))) : vars (l.map erS) = vars l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [vars, erS, ← ih]

theorem letters_er (l : List (Sym (Mk A))) : letters (l.map erS) = letters l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [letters, erS, ← ih]

theorem flatten_er (rows : List (List (Sym (Mk A)))) :
    (rows.map (List.map erS)).flatten = rows.flatten.map erS := by
  rw [List.map_flatten]

/-- The grammar over marked letters. -/
def marked (G : Grammar A N) : Grammar (Mk A) N where
  fan := G.fan
  fan_pos := G.fan_pos
  start := G.start
  start_fan := G.start_fan
  rules := {x | (x.1, erR x.2) ∈ G.rules}
  rows := fun X r h => by simpa [erR] using G.rows X _ h
  bound := fun X r h p hp => G.bound X _ h p (by
    simpa only [erR, flatten_er, vars_er] using hp)
  ordered := fun X r h i hi => by
    have := G.ordered X _ h i hi
    simpa only [erR, flatten_er, vars_er] using this

variable {G : Grammar A N}

theorem comp_er (y : Tup (Mk A)) (j : ℕ) : comp (erT y) j = er (comp y j) := by
  simp only [comp, erT, List.getElem?_map]
  cases y[j]? <;> rfl

theorem spell_er (ys : ℕ → Tup (Mk A)) (l : List (Sym (Mk A))) :
    er (spell ys l) = spell (fun i => erT (ys i)) (l.map erS) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | inl a =>
      change a.1 :: er (spell ys l) = a.1 :: spell _ (l.map erS)
      rw [ih]
    | inr p =>
      change er (comp (ys p.1) p.2 ++ spell ys l) = comp (erT (ys p.1)) p.2 ++ spell _ (l.map erS)
      rw [er_append, ih, comp_er]

theorem eval_er (r : Rule (Mk A) N) (ys : ℕ → Tup (Mk A)) :
    erT (r.eval ys) = (erR r).eval fun i => erT (ys i) := by
  simp only [erT, Rule.eval, erR, List.map_map]
  exact List.map_congr_left fun l _ => spell_er ys l

theorem Der.erase {X : N} {y : Tup (Mk A)} (h : Der (marked G) X y) : Der G X (erT y) := by
  induction h with
  | node h ys _ ih => rw [eval_er]; exact Der.node (G := G) (r := erR _) h _ ih

theorem vars_nodup {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) : (vars r.body.flatten).Nodup := by
  rw [List.nodup_iff_sublist]
  intro p hp
  have hm : p ∈ vars r.body.flatten := hp.subset (by simp)
  have h := hp.filter fun q => decide (q.1 = p.1)
  rw [G.ordered _ _ hr p.1 (G.bound _ _ hr p hm)] at h
  have hn : ((List.range (G.fan (r.child p.1))).map fun j => (p.1, j)).Nodup :=
    List.nodup_range.map fun a b h => (Prod.mk.inj h).2
  have := h.nodup hn
  simp at this

/-- Spelling with a function on variables. -/
def spellG {B : Type*} (g : ℕ × ℕ → List B) : List (Sym B) → List B
  | [] => []
  | Sum.inl a :: l => a :: spellG g l
  | Sum.inr p :: l => g p ++ spellG g l

theorem spellG_congr {B : Type*} {g g' : ℕ × ℕ → List B} : ∀ {l : List (Sym B)},
    (∀ p ∈ vars l, g p = g' p) → spellG g l = spellG g' l
  | [], _ => rfl
  | Sum.inl a :: l, h => by simp only [spellG]; rw [spellG_congr (l := l) h]
  | Sum.inr p :: l, h => by
    simp only [spellG]
    rw [h p (by simp [vars]), spellG_congr (l := l) fun q hq => h q (by simp [vars, hq])]

theorem split_row (ys : ℕ → Tup A) : ∀ (l : List (Sym A)) (w : List (Mk A)), er w = spell ys l →
    (vars l).Nodup → ∃ (l' : List (Sym (Mk A))) (g : ℕ × ℕ → List (Mk A)), l'.map erS = l ∧
      (∀ p ∈ vars l, er (g p) = comp (ys p.1) p.2) ∧ spellG g l' = w
  | [], w, h, _ => ⟨[], fun _ => [], rfl, by simp [vars], by
      have : w = [] := by simpa [er, spell] using h
      rw [this]; rfl⟩
  | Sum.inl a :: l, w, h, hn => by
    cases w with
    | nil => simp [er, spell] at h
    | cons b w =>
      simp only [er, spell, List.map_cons, List.cons.injEq] at h
      obtain ⟨l', g, h1, h2, h3⟩ := split_row ys l w h.2 hn
      exact ⟨Sum.inl b :: l', g, by
        change erS (Sum.inl b) :: l'.map erS = _
        rw [h1, ← h.1]; rfl, h2, by simp [spellG, h3]⟩
  | Sum.inr p :: l, w, h, hn => by
    classical
    obtain ⟨u, v, rfl, hu, hv⟩ := List.map_eq_append_iff.mp h
    have hn := List.nodup_cons.mp hn
    obtain ⟨l', g, h1, h2, h3⟩ := split_row ys l v hv hn.2
    refine ⟨Sum.inr p :: l', Function.update g p u, by simp [erS, ← h1], ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simpa [er] using hu
      · rw [Function.update_of_ne (fun e => hn.1 (by rw [← e]; exact hq))]; exact h2 q hq
    · simp only [spellG, Function.update_self]
      rw [← h3]
      congr 1
      refine spellG_congr fun q hq => Function.update_of_ne (fun e => hn.1 ?_) _ _
      rw [← vars_er, h1] at hq
      exact e ▸ hq

theorem split_rows (ys : ℕ → Tup A) : ∀ (rows : List (List (Sym A))) (y : Tup (Mk A)),
    erT y = rows.map (spell ys) → (vars rows.flatten).Nodup →
    ∃ (rows' : List (List (Sym (Mk A)))) (g : ℕ × ℕ → List (Mk A)),
      rows'.map (List.map erS) = rows ∧
      (∀ p ∈ vars rows.flatten, er (g p) = comp (ys p.1) p.2) ∧ rows'.map (spellG g) = y
  | [], y, h, _ => ⟨[], fun _ => [], rfl, by simp [vars], by
      have : y = [] := by simpa [erT] using h
      rw [this]; rfl⟩
  | row :: rows, y, h, hn => by
    classical
    cases y with
    | nil => simp [erT] at h
    | cons w y =>
      simp only [erT, List.map_cons, List.cons.injEq] at h
      rw [List.flatten_cons, vars_append, List.nodup_append] at hn
      obtain ⟨n1, n2, n3⟩ := hn
      obtain ⟨l', g, h1, h2, h3⟩ := split_row ys row w h.1 n1
      obtain ⟨rows', g', h4, h5, h6⟩ := split_rows ys rows y h.2 n2
      refine ⟨l' :: rows', fun p => if p ∈ vars row then g p else g' p, by simp [h1, h4], ?_, ?_⟩
      · intro p hp
        by_cases hr : p ∈ vars row
        · simp only [hr, if_true]; exact h2 p hr
        · simp only [hr, if_false]
          rw [List.flatten_cons, vars_append, List.mem_append] at hp
          exact h5 p (hp.resolve_left hr)
      · rw [List.map_cons]
        congr 1
        · rw [← h3]
          refine spellG_congr fun p hp => ?_
          rw [← vars_er, h1] at hp
          simp [hp]
        · rw [← h6]
          refine List.map_congr_left fun l hl => spellG_congr fun p hp => ?_
          have : p ∈ vars rows.flatten := by
            rw [← h4, flatten_er, vars_er]
            obtain ⟨a, b, hab⟩ := List.append_of_mem hl
            rw [hab]; simp [vars_append, hp]
          have hr : p ∉ vars row := fun hr => n3 hr this
          simp [hr]

/-- Marks can be chosen freely. -/
theorem DerH.lift {n : ℕ} {X : N} {y : Tup A} (h : DerH G n X y) :
    ∀ y' : Tup (Mk A), erT y' = y → DerH (marked G) n X y' := by
  induction h with
  | @node n X r hr ys kids ih =>
    intro y' hy
    obtain ⟨rows', g, h1, h2, h3⟩ := split_rows ys r.body y' hy (vars_nodup hr)
    let r' : Rule (Mk A) N := ⟨r.rank, r.child, rows'⟩
    have hr' : erR r' = r := by cases r; simp only [erR, r'] at *; rw [h1]
    have hmem : (X, r') ∈ (marked G).rules := by change (X, erR r') ∈ G.rules; rwa [hr']
    let zs : ℕ → Tup (Mk A) := fun i => (List.range (G.fan (r.child i))).map fun j => g (i, j)
    have hv : ∀ i < r.rank, ∀ j < G.fan (r.child i), (i, j) ∈ vars r.body.flatten := by
      intro i hi j hj
      have : (i, j) ∈ (vars r.body.flatten).filter fun p => decide (p.1 = i) := by
        rw [G.ordered _ _ hr i hi]
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      exact (List.mem_filter.mp this).1
    have e : y' = r'.eval zs := by
      rw [← h3]
      refine List.map_congr_left fun l hl => ?_
      have hl' : ∀ p ∈ vars l, comp (zs p.1) p.2 = g p := by
        intro p hp
        have hp' : p ∈ vars r.body.flatten := by
          rw [← h1, flatten_er, vars_er]
          obtain ⟨a, b, hab⟩ := List.append_of_mem hl
          rw [hab]; simp [vars_append, hp]
        have h1 := G.bound _ _ hr p hp'
        have : p ∈ (vars r.body.flatten).filter fun q => decide (q.1 = p.1) := by simp [hp']
        rw [G.ordered _ _ hr _ h1] at this
        obtain ⟨j, hj, hj'⟩ := List.mem_map.mp this
        have hj := List.mem_range.mp hj
        rw [← hj']
        simp [comp, zs, hj]
      clear hl h3
      induction l with
      | nil => rfl
      | cons a l ih =>
        cases a with
        | inl a => simp only [spellG, spell]; rw [ih hl']
        | inr p =>
          simp only [spellG, spell]
          rw [hl' p (by simp [vars]), ih fun q hq => hl' q (by simp [vars, hq])]
    rw [e]
    refine .node hmem _ fun i hi => ih i hi _ ?_
    have hl := (kids i hi).der.length
    rw [← comp_range (ys i), hl]
    simp only [erT, zs, List.map_map]
    exact List.map_congr_left fun j hj => h2 _ (hv i hi j (List.mem_range.mp hj))

theorem Der.lift {X : N} {y : Tup A} (h : Der G X y) (y' : Tup (Mk A)) (hy : erT y' = y) :
    Der (marked G) X y' := by
  obtain ⟨n, hn⟩ := h.derH
  exact (hn.lift y' hy).der

/-! ### Counting marks -/

def mk (w : List (Mk A)) : ℕ := w.countP Prod.snd

def mkT (y : Tup (Mk A)) : ℕ := (y.map mk).sum

theorem mk_append (u v : List (Mk A)) : mk (u ++ v) = mk u + mk v := List.countP_append ..

theorem mk_spell (ys : ℕ → Tup (Mk A)) (l : List (Sym (Mk A))) :
    ((vars l).map fun p => mk (comp (ys p.1) p.2)).sum ≤ mk (spell ys l) := by
  induction l with
  | nil => simp [vars]
  | cons a l ih =>
    cases a with
    | inl a =>
      simp only [vars, spell]
      exact ih.trans (by simp [mk, List.countP_cons])
    | inr p => simp only [vars, spell, mk_append, List.map_cons, List.sum_cons]; omega

theorem mkT_rows (ys : ℕ → Tup (Mk A)) (rows : List (List (Sym (Mk A)))) :
    ((vars rows.flatten).map fun p => mk (comp (ys p.1) p.2)).sum ≤ mkT (rows.map (spell ys)) := by
  induction rows with
  | nil => simp [vars]
  | cons row rows ih =>
    have := mk_spell ys row
    simp only [mkT, List.flatten_cons, vars_append, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem mkT_eval {G : Grammar (Mk A) N} {X : N} {r : Rule (Mk A) N} (hr : (X, r) ∈ G.rules)
    {ys : ℕ → Tup (Mk A)} (hy : ∀ i < r.rank, (ys i).length = G.fan (r.child i)) :
    ∑ i ∈ range r.rank, mkT (ys i) ≤ mkT (r.eval ys) := by
  refine le_trans (le_of_eq ?_) (mkT_rows ys r.body)
  rw [sum_by_child _ r.rank _ (G.bound _ _ hr)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [G.ordered _ _ hr i hi, List.map_map, ← hy i hi]
  conv_lhs => rw [← comp_range (ys i)]
  simp [mkT, Function.comp_def]

/-! ### Signatures -/

variable (τ : Typing A T)

/-- The type of the first unmarked letters, and then each marked letter with the
type of the unmarked letters after it. -/
def sig : List (Mk A) → T × List (A × T)
  | [] => (1, [])
  | (a, false) :: w => (τ.ty [a] * (sig w).1, (sig w).2)
  | (a, true) :: w => (1, (a, (sig w).1) :: (sig w).2)

def Hd (w : List (Mk A)) : Prop := w = [] ∨ ∃ a v, w = (a, true) :: v

variable {τ}

theorem sig_hd {w : List (Mk A)} (h : Hd w) : (sig τ w).1 = 1 := by
  rcases h with rfl | ⟨a, v, rfl⟩ <;> rfl

theorem sig_append {v : List (Mk A)} (hv : Hd v) : ∀ u : List (Mk A),
    sig τ (u ++ v) = ((sig τ u).1, (sig τ u).2 ++ (sig τ v).2)
  | [] => Prod.ext (sig_hd hv) rfl
  | (a, false) :: u => by simp [sig, sig_append hv u]
  | (a, true) :: u => by simp [sig, sig_append hv u]

theorem sig_split : ∀ (w : List (Mk A)) {t : T} {l₁ l₂ : List (A × T)}, sig τ w = (t, l₁ ++ l₂) →
    ∃ u v, w = u ++ v ∧ sig τ u = (t, l₁) ∧ sig τ v = (1, l₂)
  | [], t, l₁, l₂, h => by
    simp only [sig, Prod.mk.injEq, List.nil_eq, List.append_eq_nil_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], [], rfl, rfl, rfl⟩
  | (a, false) :: w, t, l₁, l₂, h => by
    simp only [sig, Prod.mk.injEq] at h
    obtain ⟨u, v, rfl, h1, h2⟩ := sig_split w (t := (sig τ w).1) (l₁ := l₁) (l₂ := l₂)
      (Prod.ext rfl h.2)
    refine ⟨(a, false) :: u, v, rfl, ?_, h2⟩
    simp only [sig, h1]
    exact Prod.ext h.1 rfl
  | (a, true) :: w, t, [], l₂, h => by
    have ht : (1 : T) = t := congrArg Prod.fst h
    refine ⟨[], (a, true) :: w, rfl, ?_, ?_⟩
    · rw [← ht]; rfl
    · rw [h, ht]; rfl
  | (a, true) :: w, t, x :: l₁, l₂, h => by
    simp only [sig, Prod.mk.injEq, List.cons_append, List.cons.injEq] at h
    obtain ⟨u, v, rfl, h1, h2⟩ := sig_split w (t := (sig τ w).1) (l₁ := l₁) (l₂ := l₂)
      (Prod.ext rfl h.2.2)
    refine ⟨(a, true) :: u, v, rfl, ?_, h2⟩
    simp only [sig, h1]
    exact Prod.ext h.1 (by rw [← h.2.1])

theorem sig_type : ∀ w : List (Mk A),
    τ.ty (er w) = (sig τ w).1 * ((sig τ w).2.map fun p => τ.ty [p.1] * p.2).prod
  | [] => by simp [sig, τ.nil]
  | (a, false) :: w => by
    have e : er ((a, false) :: w) = [a] ++ er w := rfl
    rw [e, τ.app, sig_type w]; simp [sig, mul_assoc]
  | (a, true) :: w => by
    have e : er ((a, true) :: w) = [a] ++ er w := rfl
    rw [e, τ.app, sig_type w]; simp [sig, mul_assoc]

/-- The language of a partial word, Definition 2.8. -/
def Fits (τ : Typing A T) : List (A ⊕ T) → List A → Prop
  | [], w => w = []
  | Sum.inl a :: Q, w => ∃ v, w = a :: v ∧ Fits τ Q v
  | Sum.inr t :: Q, w => ∃ u v, w = u ++ v ∧ τ.ty u = t ∧ Fits τ Q v

/-- A marked word fits with a mark at the beginning of each entry. -/
def MFits (τ : Typing A T) : List (A ⊕ T) → List (Mk A) → Prop
  | [], w => w = []
  | Sum.inl a :: Q, w => ∃ v, w = (a, true) :: v ∧ MFits τ Q v
  | Sum.inr t :: Q, w => ∃ u v, w = u ++ v ∧ Hd u ∧ τ.ty (er u) = t ∧ MFits τ Q v

theorem MFits.hd : ∀ {Q : List (A ⊕ T)} {w : List (Mk A)}, MFits τ Q w → Hd w
  | [], _, h => Or.inl h
  | Sum.inl a :: Q, _, ⟨v, h, _⟩ => Or.inr ⟨a, v, h⟩
  | Sum.inr t :: Q, _, ⟨u, v, h, hu, _, hv⟩ => by
    rcases hu with rfl | ⟨a, u, rfl⟩
    · rw [h]; exact hv.hd
    · exact Or.inr ⟨a, u ++ v, h⟩

theorem sig_nil {w : List (Mk A)} (h : sig τ w = (1, [])) : er w = [] :=
  τ.one _ (by rw [sig_type, h]; simp)

/-- The signature decides whether a word fits. -/
theorem MFits.transfer : ∀ {Q : List (A ⊕ T)} {w w' : List (Mk A)}, MFits τ Q w →
    sig τ w' = sig τ w → Fits τ Q (er w')
  | [], w, w', h, e => by
    have h : w = [] := h
    subst h
    exact sig_nil e
  | Sum.inl a :: Q, w, w', ⟨v, h, hv⟩, e => by
    have hs : sig τ w = (1, [(a, 1)] ++ (sig τ v).2) := by
      rw [h]; simp [sig, sig_hd hv.hd]
    obtain ⟨u, v', rfl, h1, h2⟩ := sig_split w' (e.trans hs)
    have hu : er u = [a] := by
      cases u with
      | nil => simp [sig] at h1
      | cons b u =>
        obtain ⟨b, m⟩ := b
        cases m with
        | false =>
          simp only [sig, Prod.mk.injEq] at h1
          have : τ.ty (er ((b, false) :: u)) = τ.ty [a] := by rw [sig_type]; simp [sig, h1]
          have h3 : τ.ty ([b] ++ er u) = τ.ty [b] * τ.ty (er u) := τ.app _ _
          have h4 : τ.ty (er u) = (sig τ u).1 * τ.ty [a] := by rw [sig_type, h1.2]; simp
          -- the first letter would have to be the identity
          have h5 := congrArg (· * (1 : T)) h1.1
          obtain ⟨u₁, u₂, rfl, h6, h7⟩ := sig_split u (t := (sig τ u).1) (l₁ := []) (l₂ := [(a, 1)])
            (Prod.ext rfl h1.2)
          have h8 : τ.ty ([b] ++ er u₁) = 1 := by
            rw [τ.app, sig_type u₁, h6]; simpa using h1.1
          simpa using τ.one _ h8
        | true =>
          simp only [sig, Prod.mk.injEq, List.cons.injEq, true_and] at h1
          have : er u = [] := sig_nil (Prod.ext h1.1.2 h1.2)
          change b :: er u = [a]
          rw [this, h1.1.1]
    refine ⟨er v', by rw [er_append, hu]; rfl, hv.transfer ?_⟩
    rw [h2]; exact Prod.ext (sig_hd hv.hd).symm rfl
  | Sum.inr t :: Q, w, w', ⟨u, v, h, hu, ht, hv⟩, e => by
    rw [h, sig_append hv.hd] at e
    obtain ⟨u', v', rfl, h1, h2⟩ := sig_split w' e
    refine ⟨er u', er v', er_append _ _, ?_, hv.transfer ?_⟩
    · rw [← ht, sig_type, sig_type, h1]
    · rw [h2]; exact Prod.ext (sig_hd hv.hd).symm rfl

/-! ### The signature as a run -/

/-- One step of the automaton that reads signatures. -/
def sigStep (τ : Typing A T) (q : List (T × A) × T) (x : Mk A) : List (T × A) × T :=
  if x.2 then (q.1 ++ [(q.2, x.1)], 1) else (q.1, q.2 * τ.ty [x.1])

def hist : T → List (A × T) → List (T × A)
  | _, [] => []
  | t, (a, u) :: l => (t, a) :: hist u l

def lastT : T → List (A × T) → T
  | t, [] => t
  | _, (_, u) :: l => lastT u l

theorem run_sig : ∀ (w : List (Mk A)) (q : List (T × A) × T),
    w.foldl (sigStep τ) q = (q.1 ++ hist (q.2 * (sig τ w).1) (sig τ w).2,
      lastT (q.2 * (sig τ w).1) (sig τ w).2)
  | [], q => by simp [sig, hist, lastT]
  | (a, false) :: w, q => by
    rw [List.foldl_cons, run_sig w]; simp [sig, sigStep, mul_assoc]
  | (a, true) :: w, q => by
    rw [List.foldl_cons, run_sig w]; simp [sig, sigStep, hist, lastT]

omit [Monoid T] in
theorem hist_inj : ∀ {l l' : List (A × T)} {t t' : T}, hist t l = hist t' l' →
    lastT t l = lastT t' l' → t = t' ∧ l = l'
  | [], [], _, _, _, h => ⟨h, rfl⟩
  | (a, u) :: l, (a', u') :: l', t, t', h, h' => by
    simp only [hist, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := hist_inj h.2 h'
    exact ⟨h.1.1, by rw [h.1.2, h1, h2]⟩
  | [], _ :: _, _, _, h, _ => by simp [hist] at h
  | _ :: _, [], _, _, h, _ => by simp [hist] at h

theorem sig_of_run {w w' : List (Mk A)}
    (h : w.foldl (sigStep τ) ([], 1) = w'.foldl (sigStep τ) ([], 1)) : sig τ w = sig τ w' := by
  rw [run_sig, run_sig] at h
  obtain ⟨h1, h2⟩ := hist_inj (by simpa using congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Prod.ext (by simpa using h1) h2

omit [Monoid T] in
theorem hist_length (t : T) (l : List (A × T)) : (hist t l).length = l.length := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => simp [hist, ih]

theorem sig_length : ∀ w : List (Mk A), (sig τ w).2.length = mk w
  | [] => rfl
  | (a, false) :: w => by simp [sig, sig_length w, mk, List.countP_cons]
  | (a, true) :: w => by simp [sig, sig_length w, mk, List.countP_cons]

/-- Along a word the state is known from the number of marks and the current type. -/
theorem state_known {w p u p' u' : List (Mk A)} (h : p ++ u = w) (h' : p' ++ u' = w)
    (hl : (p.foldl (sigStep τ) ([], 1)).1.length = (p'.foldl (sigStep τ) ([], 1)).1.length)
    (ht : (p.foldl (sigStep τ) ([], 1)).2 = (p'.foldl (sigStep τ) ([], 1)).2) :
    p.foldl (sigStep τ) ([], 1) = p'.foldl (sigStep τ) ([], 1) := by
  have key : ∀ {p u : List (Mk A)}, p ++ u = w →
      (p.foldl (sigStep τ) ([], 1)).1 <+: (w.foldl (sigStep τ) ([], 1)).1 := by
    intro p u h
    rw [← h, List.foldl_append, run_sig u]
    exact List.prefix_append _ _
  exact Prod.ext ((List.prefix_of_prefix_length_le (key h) (key h') hl.le).eq_of_length hl) ht

theorem run_marks {w p u : List (Mk A)} (h : p ++ u = w) :
    (p.foldl (sigStep τ) ([], 1)).1.length ≤ mk w := by
  rw [run_sig, ← h, mk_append]
  simp [hist_length, sig_length]

/-- Unmarked words of the same type can be exchanged. -/
def Plain (w : List (Mk A)) : Prop := mk w = 0

theorem sig_plain {w : List (Mk A)} (h : Plain w) : sig τ w = (τ.ty (er w), []) := by
  have h1 : (sig τ w).2 = [] := List.length_eq_zero_iff.mp ((sig_length w).trans h)
  exact Prod.ext (by rw [sig_type, h1]; simp) h1

theorem run_fill_plain : ∀ {vs y y' : Tup (Mk A)} (q : List (T × A) × T),
    List.Forall₂ (fun a b => Plain a ∧ Plain b ∧ τ.ty (er a) = τ.ty (er b)) y y' →
    (fill vs y).foldl (sigStep τ) q = (fill vs y').foldl (sigStep τ) q
  | [], _, _, _, _ => by simp [fill]
  | _ :: _, _, _, _, .nil => rfl
  | v :: vs, _ :: _, _ :: _, q, .cons h hs => by
    simp only [fill, List.foldl_append]
    rw [run_sig _ (v.foldl _ q), run_sig _ (v.foldl _ q), sig_plain h.1, sig_plain h.2.1, h.2.2]
    exact run_fill_plain _ hs

/-! ### Blocks -/

/-- Only the first letter of a block is marked. -/
def block : List A → List (Mk A)
  | [] => []
  | a :: w => (a, true) :: w.map fun b => (b, false)

def blocks (bs : List (List A)) : List (Mk A) := (bs.map block).flatten

theorem er_block (b : List A) : er (block b) = b := by
  cases b with
  | nil => rfl
  | cons a w => simp [block, er, Function.comp_def]

theorem er_blocks (bs : List (List A)) : er (blocks bs) = bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [blocks, er_block] using ih

theorem blocks_append (bs bs' : List (List A)) : blocks (bs ++ bs') = blocks bs ++ blocks bs' := by
  simp [blocks]

theorem mk_block (b : List A) : mk (block b) ≤ 1 := by
  cases b with
  | nil => simp [block, mk]
  | cons a w => simp [block, mk, List.countP_map, Function.comp_def]

theorem mk_blocks (bs : List (List A)) : mk (blocks bs) ≤ bs.length := by
  induction bs with
  | nil => simp [blocks, mk]
  | cons b bs ih =>
    have := mk_block b
    have e : blocks (b :: bs) = block b ++ blocks bs := by simp [blocks]
    rw [e, mk_append, List.length_cons]; omega

theorem hd_blocks (bs : List (List A)) : Hd (blocks bs) := by
  induction bs with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    cases b with
    | nil => simpa [blocks, block] using ih
    | cons a w => exact Or.inr ⟨a, _, rfl⟩

/-- An unmarked factor lies inside one block. -/
theorem plain_factor : ∀ (bs : List (List A)) {p y q : List (Mk A)}, p ++ (y ++ q) = blocks bs →
    Plain y → y ≠ [] → ∃ b ∈ bs, ∃ p' q', p' ++ er y ++ q' = b
  | [], p, y, q, h, _, hy => by
    simp only [blocks, List.map_nil, List.flatten_nil, List.append_eq_nil_iff] at h
    exact (hy h.2.1).elim
  | b :: bs, p, y, q, h, hp, hy => by
    have e : blocks (b :: bs) = block b ++ blocks bs := by simp [blocks]
    rw [e] at h
    rcases List.append_eq_append_iff.mp h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · rcases List.append_eq_append_iff.mp h2 with ⟨d, h3, h4⟩ | ⟨d, h3, h4⟩
      · refine ⟨b, by simp, er p, er d, ?_⟩
        rw [← er_block b, h1, h3]; simp
      · -- the part after the block would begin with a mark
        have hd : d = [] := by
          rcases hd_blocks bs with h5 | ⟨a, v, h5⟩
          · rw [h5] at h4
            exact (List.append_eq_nil_iff.mp h4.symm).1
          · cases d with
            | nil => rfl
            | cons x d =>
              rw [h5] at h4
              have hx : (a, true) = x := (List.cons.inj h4).1
              rw [Plain, h3, ← hx, mk_append] at hp
              simp [mk, List.countP_cons] at hp
        refine ⟨b, by simp, er p, [], ?_⟩
        rw [← er_block b, h1, h3, hd]; simp
    · obtain ⟨b', hb, h3⟩ := plain_factor bs h2.symm hp hy
      exact ⟨b', by simp [hb], h3⟩

end P13.General
