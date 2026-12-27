import P13.GeneralSamples
import P13.EditionDec28
import P13.BinaryPresentation
import P13.GeneralRuleReach
import P13.OriginalRuleUseTools

/-! MCFGs of fan-out one are CFGs, possibly with empty right-hand sides. -/
namespace P13.General

open Finset P11.FixedTyping P13.OriginalThickness

variable {A N : Type*}

def sy (r : Rule A N) : Sym A → A ⊕ N
  | Sum.inl a => Sum.inl a
  | Sum.inr p => Sum.inr (r.child p.1)

def rhs (r : Rule A N) : List (A ⊕ N) := r.body.flatten.map (sy r)

open Classical in
noncomputable def toCFG (G : Grammar A N) (P : Finset (N × Rule A N)) : GeneralCFG N A :=
  ⟨{G.start}, P.image fun x => (x.1, rhs x.2)⟩

variable {G : Grammar A N} {P : Finset (N × Rule A N)}

theorem rule_mem (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) :
    (X, rhs r) ∈ (toCFG G P).rules := by
  classical
  exact mem_image.mpr ⟨(X, r), (hP _).mp hr, rfl⟩

theorem mem_rule (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) {X : N} {ss : List (A ⊕ N)}
    (h : (X, ss) ∈ (toCFG G P).rules) : ∃ r, (X, r) ∈ G.rules ∧ rhs r = ss := by
  classical
  obtain ⟨⟨Y, r⟩, hx, he⟩ := mem_image.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  exact ⟨r, (hP _).mpr hx, he⟩

theorem single_row (hF : ∀ X, G.fan X = 1) {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules)
    (ys : ℕ → Tup A) : r.eval ys = [spell ys r.body.flatten] := by
  have h := G.rows _ _ hr
  rw [hF] at h
  obtain ⟨row, hrow⟩ := List.length_eq_one_iff.mp h
  simp [Rule.eval, hrow]

theorem var_zero (hF : ∀ X, G.fan X = 1) {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {p : ℕ × ℕ}
    (hp : p ∈ vars r.body.flatten) : p.1 < r.rank ∧ p.2 = 0 := by
  have h1 := G.bound _ _ hr p hp
  have : p ∈ (vars r.body.flatten).filter (fun q => decide (q.1 = p.1)) := by simp [hp]
  rw [G.ordered _ _ hr _ h1, hF] at this
  obtain ⟨j, hj, he⟩ := List.mem_map.mp this
  refine ⟨h1, ?_⟩
  rw [← he]
  have := List.mem_range.mp hj
  simp only; omega

theorem zero_var (hF : ∀ X, G.fan X = 1) {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {i : ℕ}
    (hi : i < r.rank) : (i, 0) ∈ vars r.body.flatten := by
  have : (i, 0) ∈ (vars r.body.flatten).filter (fun q => decide (q.1 = i)) := by
    rw [G.ordered _ _ hr _ hi, hF]; simp
  exact (List.mem_filter.mp this).1

theorem parse_row {C : GeneralCFG N A} {r : Rule A N} {ys : ℕ → Tup A} : ∀ l : List (Sym A),
    (∀ p ∈ vars l, C.Parse [.inr (r.child p.1)] (comp (ys p.1) p.2)) →
    C.Parse (l.map (sy r)) (spell ys l)
  | [], _ => .nil
  | Sum.inl a :: l, h => .letter (parse_row l h)
  | Sum.inr p :: l, h => (h p (by simp [vars])).append
      (parse_row l fun q hq => h q (by simp [vars, hq]))

theorem Der.parse (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) (hF : ∀ X, G.fan X = 1) {X : N} {y : Tup A}
    (h : Der G X y) : (toCFG G P).Parse [.inr X] (comp y 0) := by
  induction h with
  | @node X r hr ys _ ih =>
    rw [single_row hF hr]
    have := GeneralCFG.Parse.step (rule_mem hP hr) (parse_row (ys := ys) _ fun p hp => by
      obtain ⟨h1, h2⟩ := var_zero hF hr hp
      rw [h2]; exact ih p.1 h1) .nil
    simpa [comp] using this

/-- A parse of a sentential list, cut at the nonterminals. -/
def Cuts (G : Grammar A N) : List (A ⊕ N) → List A → Prop
  | [], w => w = []
  | Sum.inl a :: ss, w => ∃ v, w = a :: v ∧ Cuts G ss v
  | Sum.inr X :: ss, w => ∃ u v, w = u ++ v ∧ Der G X [u] ∧ Cuts G ss v

theorem Cuts.values {r : Rule A N} : ∀ (l : List (Sym A)) {w : List A}, (vars l).Nodup →
    (∀ p ∈ vars l, p.2 = 0) → Cuts G (l.map (sy r)) w →
    ∃ g : ℕ → List A, (∀ p ∈ vars l, Der G (r.child p.1) [g p.1]) ∧ spell (fun i => [g i]) l = w
  | [], w, _, _, h => by
    have h : w = [] := h
    exact ⟨fun _ => [], by simp [vars], by rw [h]; rfl⟩
  | Sum.inl a :: l, w, hn, h0, ⟨v, hv, h⟩ => by
    obtain ⟨g, h1, h2⟩ := Cuts.values l hn h0 h
    exact ⟨g, h1, by simp only [spell, h2, hv]⟩
  | Sum.inr p :: l, w, hn, h0, ⟨u, v, hv, hu, h⟩ => by
    have hn := List.nodup_cons.mp hn
    obtain ⟨g, h1, h2⟩ := Cuts.values l hn.2 (fun q hq => h0 q (by simp [vars, hq])) h
    have hp0 := h0 p (by simp [vars])
    have hne : ∀ q ∈ vars l, q.1 ≠ p.1 := by
      intro q hq e
      apply hn.1
      have : q = p := Prod.ext e ((h0 q (by simp [vars, hq])).trans hp0.symm)
      rw [← this]; exact hq
    refine ⟨Function.update g p.1 u, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simpa using hu
      · rw [Function.update_of_ne (hne q hq)]; exact h1 q hq
    · have e : spell (fun i => [Function.update g p.1 u i]) l = spell (fun i => [g i]) l :=
        spell_congr fun q hq => by rw [Function.update_of_ne (hne q hq)]
      simp only [spell, e, h2, hv, Function.update_self, hp0]
      rfl

theorem parse_cuts (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) (hF : ∀ X, G.fan X = 1) {ss : List (A ⊕ N)}
    {w : List A} (h : (toCFG G P).Parse ss w) : Cuts G ss w := by
  induction h with
  | nil => rfl
  | letter _ ih => exact ⟨_, rfl, ih⟩
  | step hr _ _ ih1 ih2 =>
    refine ⟨_, _, rfl, ?_, ih2⟩
    obtain ⟨r, hr', rfl⟩ := mem_rule hP hr
    obtain ⟨g, h1, h2⟩ := Cuts.values _ (vars_nodup hr') (fun p hp => (var_zero hF hr' hp).2) ih1
    rw [← h2, ← single_row hF hr']
    exact .node hr' _ fun i hi => h1 (i, 0) (zero_var hF hr' hi)

theorem lang_toCFG (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) (hF : ∀ X, G.fan X = 1) :
    (toCFG G P).lang = words (lang G) := by
  ext w
  constructor
  · rintro ⟨X, hX, u, hu, rfl⟩
    obtain rfl := mem_singleton.mp hX
    obtain ⟨u', v, he, hd, hv⟩ := parse_cuts hP hF hu
    have hv : v = [] := hv
    rw [hv, List.append_nil] at he
    change Der G G.start [u]
    rw [he]; exact hd
  · intro hw
    exact ⟨G.start, mem_singleton_self _, w.toList, by simpa [comp] using Der.parse hP hF hw, rfl⟩

theorem uses_row {C : GeneralCFG N A} {n : C.RuleName} {r : Rule A N} {i : ℕ} {u : List A}
    (hu : Uses C n [.inr (r.child i)] u) {ys : ℕ → Tup A} (hy : comp (ys i) 0 = u) :
    ∀ l : List (Sym A), (∀ p ∈ vars l, C.Parse [.inr (r.child p.1)] (comp (ys p.1) p.2)) →
    (i, 0) ∈ vars l → Uses C n (l.map (sy r)) (spell ys l)
  | [], _, h => by simp [vars] at h
  | Sum.inl a :: l, h, hi => .letter (uses_row hu hy l h hi)
  | Sum.inr p :: l, h, hi => by
    have hl := fun q (hq : q ∈ vars l) => h q (by simp [vars, hq])
    rcases List.mem_cons.mp hi with rfl | hi
    · simp only [spell, hy]
      exact hu.append_parse (parse_row l hl)
    · exact .prepend_parse (h p (by simp [vars])) (uses_row hu hy l hl hi)

theorem uses_ctx (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) (hF : ∀ X, G.fan X = 1) {X : N} {vs : Tup A}
    (h : Ctx G X vs) {n : (toCFG G P).RuleName} : ∀ u, Uses (toCFG G P) n [.inr X] u →
      Uses (toCFG G P) n [.inr G.start] (fill vs [u]) := by
  induction h with
  | root => intro u hu; simpa [fill] using hu
  | @step X vs hX r hr i hi ys kids ih =>
    intro u hu
    rw [fill_down hr hi hX.length ys (by simp [hF]), single_row hF hr]
    refine ih _ ?_
    have hy : comp (Function.update ys i [u] i) 0 = u := by simp [comp]
    have := uses_row hu hy r.body.flatten (fun p hp => by
      obtain ⟨h1, h2⟩ := var_zero hF hr hp
      rw [h2]
      by_cases hpi : p.1 = i
      · rw [hpi, hy]; exact hu.to_parse
      · rw [Function.update_of_ne hpi]; exact (kids _ h1 hpi).parse hP hF) (zero_var hF hr hi)
    simpa using Uses.body (rule_mem hP hr) this .nil

theorem thickness_toCFG (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) (hF : ∀ X, G.fan X = 1) {t : ℕ}
    (hT : ThickLE G t) : RuleThickness (toCFG G P) t := by
  refine ⟨hT.1, ?_⟩
  rintro ⟨⟨X, ss⟩, hm⟩
  obtain ⟨r, hr, rfl⟩ := mem_rule hP hm
  obtain ⟨vs, ys, hv, hy, hl⟩ := hT.2 X r hr
  refine ⟨G.start, mem_singleton_self _, _, ?_, hl⟩
  rw [single_row hF hr]
  refine uses_ctx hP hF hv _ ?_
  have hp : (toCFG G P).Parse (rhs r) (spell ys r.body.flatten) := parse_row _ fun p hp => by
    obtain ⟨h1, h2⟩ := var_zero hF hr hp
    rw [h2]; exact (hy _ h1).parse hP hF
  simpa using Uses.here (r := ⟨(X, rhs r), hm⟩) (ss := []) hp .nil

theorem size_toCFG [Fintype N] : (toCFG G P).presentationSize ≤ size P := by
  classical
  refine le_trans (Finset.sum_image_le_of_nonneg (g := fun x : N × Rule A N => (x.1, rhs x.2))
    fun _ _ => Nat.zero_le _) ?_
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (Nat.le_add_left _ _)
  simp only [rhs, List.length_map]; omega

theorem trim_nonempty (hG : Trim G) : (lang G).Nonempty := by
  obtain ⟨y, hy⟩ := hG.productive G.start
  have hl := hy.length
  rw [G.start_fan] at hl
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
  exact ⟨w, hy⟩

end P13.General
