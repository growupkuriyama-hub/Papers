import P13.PrintedThickness
import P13.PrintedUniform
import P13.PrintedSemigroup
import P13.CFLPumping
import P13.ThreeBlocks

/-! The classes C_{f,h} of the conclusion. For the typing by the set of letters on five letters the
four inclusions in the table are strict, C_{1,1} and C_{2,2} are incomparable, and C_{2,1} is not
identifiable. For f ≤ h every class is identifiable. The language MIX is not context-free. -/
namespace P13.Printed

open Finset P11 P11.FixedTyping P13.General P13.Observation P13.MainEvidence
open P13.TupleContext hiding fill

/-! ### The classes -/

/-- C_{f,h}(s): the languages of trim MCFGs of fan-out at most f, of any rank, that satisfy the
conditions up to h holes. The case f > h is allowed. -/
def Cls {A S : Type} [Semigroup S] (s : PosWord A →ₙ* S) (f h : ℕ) : Set (Set (List A)) :=
  {L | L ∈ Promise s h ∧ ∃ (N : Type) (_ : Fintype N) (G : Grammar A N) (P : Finset (N × Rule A N)),
    (∀ x, x ∈ G.rules ↔ x ∈ P) ∧ Trim G ∧ (∀ X, G.fan X ≤ f) ∧ lang G = L}

section General
variable {A S : Type} [Semigroup S] {s : PosWord A →ₙ* S}

/-- More fan-out gives a larger class, more holes give a smaller class. -/
theorem cls_mono {f f' h h' : ℕ} (hf : f ≤ f') (hh : h' ≤ h) : Cls s f h ⊆ Cls s f' h' := by
  rintro L ⟨h1, N, _, G, P, h2, h3, h4, h5⟩
  exact ⟨fun d h0 hd => h1 d h0 (hd.trans hh), N, inferInstance, G, P, h2, h3, fun X => (h4 X).trans hf, h5⟩

/-- A trim grammar with finitely many rules has a finite rule thickness. -/
theorem exists_thick {N : Type*} {G : Grammar A N} {P : Finset (N × Rule A N)}
    (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) (hG : Trim G) : ∃ t, ThickLE G t := by
  classical
  choose vs hv using hG.occurs
  choose y hy using hG.productive
  let len : N × Rule A N → ℕ := fun x => (fill (vs x.1) (x.2.eval fun i => y (x.2.child i))).length
  refine ⟨P.sup len + 1, by omega, fun X r hr => ⟨vs X, fun i => y (r.child i), hv X, fun i _ => hy _, ?_⟩⟩
  exact (Finset.le_sup (f := len) ((hP (X, r)).mp hr)).trans (Nat.le_succ _)

theorem cls_target {f h : ℕ} {L : Set (List A)} (hL : L ∈ Cls s f h) : IsTarget s f h (words L) := by
  obtain ⟨h1, N, _, G, P, h2, h3, h4, rfl⟩ := hL
  obtain ⟨t, ht⟩ := exists_thick h2 h3
  exact ⟨N, _, G, P, t, ⟨h3, h2, h4, ht, promise_iff.mp h1⟩, rfl⟩

/-- For f ≤ h one learner identifies the whole class, for every typing. No condition TC(s) is needed. -/
theorem cls_identifiable [Finite A] [Finite S] {f h : ℕ} (hf : 1 ≤ f) (hfh : f ≤ h) :
    ∃ (H : Type) (learner : List (Word A) → H) (lan : H → Set (Word A)),
      ∀ L ∈ Cls s f h, TxtExOn learner lan (words L) := by
  classical
  letI := Fintype.ofFinite S
  letI := Fintype.ofFinite A
  letI : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  let op : Finset (Word A) → Finset (Word A) := fun K => K
  let lan : Finset (Word A) → Set (Word A) := fun K => words (lang (MRecAll s (dataSet K) f))
  have sub : ∀ {K : Finset (Word A)} {L : Set (Word A)}, (K : Set (Word A)) ⊆ L →
      dataSet K ⊆ {w | FreeMonoid.ofList w ∈ L} := fun h w hw => h hw
  have hV : OperatorTexts.Valid op lan {L | {w : List A | FreeMonoid.ofList w ∈ L} ∈ Promise s h} := by
    intro K L hL hK
    obtain ⟨h1, h2⟩ := mrec_sound (cap := fun _ => True) hf hfh hL trivial (sub hK)
    exact ⟨fun w hw => h1 hw, fun w hw => h2 hw⟩
  have h0 : lan (op ∅) = ∅ := by
    refine OperatorTexts.operator_empty_language op lan hV ?_
    intro d _ _ x y _ _ _ _ _ ⟨E, _, h1, _⟩
    exact h1.elim
  refine ⟨Finset (Word A), Conservative.learner op lan (op ∅), lan, ?_⟩
  rintro L ⟨h1, N, _, G, P, h2, h3, h4, rfl⟩
  have hT : Target G s f h := ⟨h4, hfh, h1⟩
  obtain ⟨c1, c2, c3⟩ := (witness_characteristic hT hf h2).1
  refine Conservative.identifies op lan (op ∅) hV h0 (F := c1.toFinset.image FreeMonoid.ofList) ?_ ⟨?_, ?_⟩
  · exact h1
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_coe.mp hw)
    exact c2 (c1.mem_toFinset.mp hu)
  · intro K hFK hKL
    have hfin : (dataSet K).Finite := by
      refine (K.finite_toSet.image FreeMonoid.toList).subset fun w hw => ⟨FreeMonoid.ofList w, hw, rfl⟩
    have := c3 (dataSet K) hfin (fun w hw => hFK (mem_image.mpr ⟨w, c1.mem_toFinset.mpr hw, rfl⟩))
      fun w hw => hKL hw
    exact congrArg words this

/-- A class with one fan-out contains only context-free languages. -/
theorem cls_context_free {h : ℕ} {L : Set (List A)} (hL : L ∈ Cls s 1 h) :
    ∃ (N : Type) (_ : Fintype N) (C : GeneralCFG N A), C.lang = words L := by
  obtain ⟨_, N, _, G, P, h2, _, h4, rfl⟩ := hL
  exact ⟨N, inferInstance, toCFG G P, lang_toCFG h2 fun X => le_antisymm (h4 X) (G.fan_pos X)⟩

end General

/-! ### The cross-serial language of Example 8.1 -/

namespace Cross
open P13.Examples.Crossing

/-- The letters a, b (for A₁, A₂) and c, d. -/
def fst (i : Bool) : Letter := if i then 1 else 0
def snd (i : Bool) : Letter := if i then 4 else 3

/-- The printed grammar; A₁ is `some false`, A₂ is `some true`. -/
inductive R : Option Bool → Rule Letter (Option Bool) → Prop
  | leaf (i : Bool) : R (some i) ⟨0, fun _ => none, [[Sum.inl (fst i)], [Sum.inl (snd i)]]⟩
  | step (i : Bool) : R (some i) ⟨1, fun _ => some i,
      [[Sum.inl (fst i), Sum.inr (0, 0)], [Sum.inl (snd i), Sum.inr (0, 1)]]⟩
  | top : R none ⟨2, fun i => some (decide (i ≠ 0)),
      [[Sum.inr (0, 0), Sum.inr (1, 0), Sum.inl 2, Sum.inr (0, 1), Sum.inr (1, 1)]]⟩

def G : Grammar Letter (Option Bool) where
  fan X := if X = none then 1 else 2
  fan_pos X := by split_ifs <;> decide
  start := none
  start_fan := rfl
  rules := {p | R p.1 p.2}
  rows := by rintro X r (_ | _ | _) <;> rfl
  bound := by
    rintro X r (_ | _ | _) p hp <;> simp [vars] at hp
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl | rfl | rfl <;> simp
  ordered := by
    rintro X r (_ | _ | _) i hi
    · exact absurd hi (Nat.not_lt_zero i)
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp [vars, List.range_succ]
    · revert i
      exact two_children (by simp [vars, List.range_succ]) (by simp [vars, List.range_succ])

open Classical in
noncomputable def table : Finset (Option Bool × Rule Letter (Option Bool)) :=
  (univ.image fun i : Bool => (some i, ⟨0, fun _ => none, [[Sum.inl (fst i)], [Sum.inl (snd i)]]⟩)) ∪
  ((univ.image fun i : Bool => (some i, ⟨1, fun _ => some i,
      [[Sum.inl (fst i), Sum.inr (0, 0)], [Sum.inl (snd i), Sum.inr (0, 1)]]⟩)) ∪
  {(none, ⟨2, fun i => some (decide (i ≠ 0)),
      [[Sum.inr (0, 0), Sum.inr (1, 0), Sum.inl 2, Sum.inr (0, 1), Sum.inr (1, 1)]]⟩)})

theorem mem_table (x : Option Bool × Rule Letter (Option Bool)) : x ∈ G.rules ↔ x ∈ table := by
  classical
  obtain ⟨X, r⟩ := x
  simp only [table, mem_union, mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro (i | i | _)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨i, h⟩ | ⟨i, h⟩ | h)
    · rw [← h]; exact R.leaf i
    · rw [← h]; exact R.step i
    · rw [h]; exact R.top

theorem pair_yields (i : Bool) (y : Tup Letter) : Der G (some i) y ↔
    ∃ n, 0 < n ∧ y = [List.replicate n (fst i), List.replicate n (snd i)] := by
  constructor
  · intro h
    generalize hX : some i = X at h
    induction h with
    | @node X r hr ys _ ih =>
      rcases hr with j | j | _
      · obtain rfl := Option.some.inj hX
        exact ⟨1, Nat.one_pos, by simp [Rule.eval, General.spell]⟩
      · obtain rfl := Option.some.inj hX
        obtain ⟨n, hn, e⟩ := ih 0 Nat.one_pos rfl
        exact ⟨n+1, Nat.succ_pos _, by simp [Rule.eval, General.spell, e, comp, List.replicate_succ]⟩
      · simp at hX
  · rintro ⟨n, hn, rfl⟩
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | h
      · have := Der.node (G := G) (.leaf i) (fun _ => []) fun j hj => absurd hj (Nat.not_lt_zero j)
        simpa [Rule.eval, General.spell] using this
      · have := Der.node (G := G) (R.step i) (fun _ => [List.replicate n (fst i), List.replicate n (snd i)])
          fun _ _ => ih h
        simpa [Rule.eval, General.spell, comp, List.replicate_succ] using this

theorem lang_eq : words (lang G) = language := by
  ext w
  constructor
  · intro h
    have h : Der G none [w.toList] := h
    generalize hX : (none : Option Bool) = X at h
    generalize hy : [w.toList] = y at h
    cases h with
    | node hr ys kids =>
      rcases hr with i | i | _
      · simp at hX
      · simp at hX
      · obtain ⟨n, hn, e⟩ := (pair_yields false _).mp (by simpa using kids 0 Nat.zero_lt_two)
        obtain ⟨m, hm, e'⟩ := (pair_yields true _).mp (by simpa using kids 1 Nat.one_lt_two)
        refine ⟨n, m, hn, hm, ?_⟩
        simpa [Rule.eval, General.spell, e, e', comp, word, fst, snd] using hy
  · rintro ⟨n, m, hn, hm, hw⟩
    have := Der.node (G := G) (.top) (fun i => if i = 0 then
        [List.replicate n (fst false), List.replicate n (snd false)] else
        [List.replicate m (fst true), List.replicate m (snd true)])
      (two_children (by simpa using (pair_yields false _).mpr ⟨n, hn, rfl⟩)
        (by simpa using (pair_yields true _).mpr ⟨m, hm, rfl⟩))
    change Der G none [w.toList]
    rw [hw]
    simpa [Rule.eval, General.spell, comp, word, fst, snd] using this

theorem trim : Trim G := by
  have hp : ∀ i, Der G (some i) [List.replicate 1 (fst i), List.replicate 1 (snd i)] := fun i =>
    (pair_yields i _).mpr ⟨1, Nat.one_pos, rfl⟩
  have hk : ∀ j < 2, Der G (some (decide (j ≠ 0)))
      [List.replicate 1 (fst (decide (j ≠ 0))), List.replicate 1 (snd (decide (j ≠ 0)))] :=
    fun j _ => hp _
  constructor
  · rintro (_ | i)
    · exact ⟨_, .root⟩
    · cases i with
      | false => exact ⟨_, Ctx.step (G := G) .root R.top (i := 0) Nat.zero_lt_two _ fun j hj _ => hk j hj⟩
      | true => exact ⟨_, Ctx.step (G := G) .root R.top (i := 1) Nat.one_lt_two _ fun j hj _ => hk j hj⟩
  · rintro (_ | i)
    · exact ⟨_, Der.node (G := G) (.top) _ hk⟩
    · exact ⟨_, hp i⟩

theorem mem_cls (h : ℕ) : lang G ∈ Cls contentTyping 2 h :=
  ⟨fun d h0 _ => (sub_iff h0).mpr (by rw [lang_eq]; exact crossing_substitution d), _, inferInstance, G,
    table, mem_table, trim, fun X => by simp only [G]; split_ifs <;> omega, rfl⟩

theorem not_mem_cls (h : ℕ) : lang G ∉ Cls contentTyping 1 h := by
  intro hm
  obtain ⟨N, _, C, hC⟩ := cls_context_free hm
  refine CFGPumping.crossing_not_generated_by_cfg C fun w => ?_
  rw [hC, lang_eq, membership_counts]; rfl

end Cross

/-! ### The language {aⁿ#aⁿ} -/

namespace Twin
open P13.Examples.Crossing

/-- S₀ → aS₀a | #. -/
inductive R : Unit → Rule Letter Unit → Prop
  | wrap : R () ⟨1, fun _ => (), [[Sum.inl 0, Sum.inr (0, 0), Sum.inl 0]]⟩
  | mark : R () ⟨0, fun _ => (), [[Sum.inl 2]]⟩

def G : Grammar Letter Unit where
  fan _ := 1
  fan_pos _ := Nat.one_pos
  start := ()
  start_fan := rfl
  rules := {p | R p.1 p.2}
  rows := by rintro X r (_ | _) <;> rfl
  bound := by rintro X r (_ | _) p hp <;> simp [vars] at hp; simp [hp]
  ordered := by
    rintro X r (_ | _) i hi
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp [vars, List.range_succ]
    · exact absurd hi (Nat.not_lt_zero i)

open Classical in
noncomputable def table : Finset (Unit × Rule Letter Unit) :=
  {((), ⟨1, fun _ => (), [[Sum.inl 0, Sum.inr (0, 0), Sum.inl 0]]⟩), ((), ⟨0, fun _ => (), [[Sum.inl 2]]⟩)}

theorem mem_table (x : Unit × Rule Letter Unit) : x ∈ G.rules ↔ x ∈ table := by
  classical
  obtain ⟨X, r⟩ := x
  simp only [table, mem_insert, mem_singleton]
  constructor
  · rintro (_ | _); exacts [Or.inl rfl, Or.inr rfl]
  · rintro (h | h) <;> rw [h]; exacts [R.wrap, R.mark]

theorem mem_lang (w : List Letter) : w ∈ lang G ↔ ∃ n, w = List.replicate n 0 ++ 2 :: List.replicate n 0 := by
  constructor
  · intro h
    have h : Der G () [w] := h
    have key : ∀ {X y}, Der G X y → ∃ n, y = [List.replicate n 0 ++ 2 :: List.replicate n 0] := by
      intro X y h
      induction h with
      | node hr ys _ ih =>
        rcases hr with _ | _
        · obtain ⟨n, e⟩ := ih 0 Nat.one_pos
          refine ⟨n+1, ?_⟩
          simp only [Rule.eval, List.map_cons, List.map_nil, General.spell, e]
          simp [comp, List.replicate_succ, ← List.replicate_succ']
        · exact ⟨0, rfl⟩
    obtain ⟨n, e⟩ := key h
    exact ⟨n, (List.cons.inj e).1⟩
  · rintro ⟨n, rfl⟩
    change Der G () _
    induction n with
    | zero => exact Der.node (G := G) (.mark) (fun _ => []) fun j hj => absurd hj (Nat.not_lt_zero j)
    | succ n ih =>
      have := Der.node (G := G) (.wrap) (fun _ => [List.replicate n 0 ++ 2 :: List.replicate n 0])
        fun _ _ => ih
      simp only [Rule.eval, List.map_cons, List.map_nil, General.spell] at this
      simpa [comp, List.replicate_succ, ← List.replicate_succ'] using this

theorem trim : Trim G :=
  ⟨fun _ => ⟨_, .root⟩, fun _ => ⟨_, (mem_lang _).mpr ⟨0, rfl⟩⟩⟩

theorem lang_eq : lang G = palindromesOver {0} 2 := by
  ext w
  rw [mem_lang]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate n 0, fun a ha => List.eq_of_mem_replicate ha, by simp⟩
  · rintro ⟨u, hu, rfl⟩
    have := List.eq_replicate_of_mem fun a ha => hu a ha
    exact ⟨u.length, by rw [this]; simp⟩

theorem mem_cls (f : ℕ) (hf : 1 ≤ f) : lang G ∈ Cls contentTyping f 1 :=
  ⟨by rw [lang_eq]; exact palindromesOver_one_hole _ (by simp), _, inferInstance, G, table, mem_table,
    trim, fun _ => hf, rfl⟩

theorem not_mem_cls (f h : ℕ) (hh : 2 ≤ h) : lang G ∉ Cls contentTyping f h := by
  rintro ⟨h1, _⟩
  haveI : Finite Contents := inferInstanceAs (Finite {C : Finset Letter // C.Nonempty})
  refine marked_no_typing contentTyping (a := 0) (c := 2) (fun m n => ?_) (h1 2 (by omega) hh)
  rw [mem_lang]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨e1, e2⟩ := marked_unique (marker_not_mem (by decide) _) (marker_not_mem (by decide) _) hk
    have e1 := congrArg List.length e1
    have e2 := congrArg List.length e2
    simp at e1 e2; omega
  · rintro rfl; exact ⟨_, rfl⟩

end Twin

/-! ### The language L_* of Section 2.4 -/

namespace Star
open P13.Examples.ThreeBlocks (w L)

/-- S₀ → x₁x₂, B → (b, d) | (a x₁ c, x₂ e). -/
inductive R : Option Unit → Rule (Fin 5) (Option Unit) → Prop
  | top : R none ⟨1, fun _ => some (), [[Sum.inr (0, 0), Sum.inr (0, 1)]]⟩
  | base : R (some ()) ⟨0, fun _ => none, [[Sum.inl 1], [Sum.inl 3]]⟩
  | step : R (some ()) ⟨1, fun _ => some (),
      [[Sum.inl 0, Sum.inr (0, 0), Sum.inl 2], [Sum.inr (0, 1), Sum.inl 4]]⟩

def G : Grammar (Fin 5) (Option Unit) where
  fan X := if X = none then 1 else 2
  fan_pos X := by split_ifs <;> decide
  start := none
  start_fan := rfl
  rules := {p | R p.1 p.2}
  rows := by rintro X r (_ | _ | _) <;> rfl
  bound := by
    rintro X r (_ | _ | _) p hp <;> simp [vars] at hp
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
  ordered := by
    rintro X r (_ | _ | _) i hi
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp [vars, List.range_succ]
    · exact absurd hi (Nat.not_lt_zero i)
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp [vars, List.range_succ]

open Classical in
noncomputable def table : Finset (Option Unit × Rule (Fin 5) (Option Unit)) :=
  {(none, ⟨1, fun _ => some (), [[Sum.inr (0, 0), Sum.inr (0, 1)]]⟩),
    (some (), ⟨0, fun _ => none, [[Sum.inl 1], [Sum.inl 3]]⟩),
    (some (), ⟨1, fun _ => some (), [[Sum.inl 0, Sum.inr (0, 0), Sum.inl 2], [Sum.inr (0, 1), Sum.inl 4]]⟩)}

theorem mem_table (x : Option Unit × Rule (Fin 5) (Option Unit)) : x ∈ G.rules ↔ x ∈ table := by
  classical
  obtain ⟨X, r⟩ := x
  simp only [table, mem_insert, mem_singleton]
  constructor
  · rintro (_ | _ | _); exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (h | h | h) <;> rw [h]; exacts [R.top, R.base, R.step]

def pairN (n : ℕ) : Tup (Fin 5) :=
  [List.replicate n 0 ++ 1 :: List.replicate n 2, 3 :: List.replicate n 4]

theorem pair_yields (y : Tup (Fin 5)) : Der G (some ()) y ↔ ∃ n, y = pairN n := by
  constructor
  · intro h
    generalize hX : some () = X at h
    induction h with
    | node hr ys _ ih =>
      rcases hr with _ | _ | _
      · simp at hX
      · exact ⟨0, rfl⟩
      · obtain ⟨n, e⟩ := ih 0 Nat.one_pos rfl
        refine ⟨n+1, ?_⟩
        simp only [Rule.eval, List.map_cons, List.map_nil, General.spell, e]
        simp [pairN, comp, List.replicate_succ, ← List.replicate_succ']
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact Der.node (G := G) (.base) (fun _ => []) fun j hj => absurd hj (Nat.not_lt_zero j)
    | succ n ih =>
      have := Der.node (G := G) R.step (fun _ => pairN n) fun _ _ => ih
      simp only [Rule.eval, List.map_cons, List.map_nil, General.spell] at this
      simpa [pairN, comp, List.replicate_succ, ← List.replicate_succ'] using this

theorem lang_eq : words (lang G) = L := by
  ext v
  constructor
  · intro h
    have h : Der G none [v.toList] := h
    generalize hX : (none : Option Unit) = X at h
    generalize hy : [v.toList] = y at h
    cases h with
    | node hr ys kids =>
      rcases hr with _ | _ | _
      · obtain ⟨n, e⟩ := (pair_yields _).mp (kids 0 Nat.one_pos)
        refine ⟨n, FreeMonoid.toList.injective ?_⟩
        have : v.toList = w n := by
          simpa [Rule.eval, General.spell, e, pairN, comp, w] using hy
        exact this.symm
      · simp at hX
      · simp at hX
  · rintro ⟨n, rfl⟩
    have := Der.node (G := G) (.top) (fun _ => pairN n) fun _ _ => (pair_yields _).mpr ⟨n, rfl⟩
    change Der G none [w n]
    simpa [Rule.eval, General.spell, pairN, comp, w] using this

theorem trim : Trim G := by
  have hp : Der G (some ()) (pairN 0) := (pair_yields _).mpr ⟨0, rfl⟩
  constructor
  · rintro (_ | _)
    · exact ⟨_, .root⟩
    · exact ⟨_, Ctx.step (G := G) .root R.top (i := 0) Nat.one_pos (fun _ => pairN 0) fun _ _ _ => hp⟩
  · rintro (_ | _)
    · exact ⟨_, Der.node (G := G) (.top) (fun _ => pairN 0) fun _ _ => hp⟩
    · exact ⟨_, hp⟩

variable {S : Type} [Semigroup S] (s : PosWord (Fin 5) →ₙ* S)

theorem one_hole {K : Set (List (Fin 5))} (hK : words K ⊆ L) : K ∈ Promise s 1 := by
  intro d h0 hd
  obtain rfl : d = 1 := by omega
  exact (sub_iff Nat.one_pos).mpr ((subAt_one_iff s _).mpr (Examples.ThreeBlocks.all_subsets s hK))

theorem mem_cls : lang G ∈ Cls s 2 1 :=
  ⟨one_hole s lang_eq.le, _, inferInstance, G, table, mem_table, trim,
    fun X => by simp only [G]; split_ifs <;> omega, rfl⟩

end Star

/-- A finite nonempty language has a presentation with one nonterminal, of fan-out one. -/
theorem finite_presentation {A : Type} {K : Set (List A)} (hK : K.Finite) (hne : K.Nonempty) :
    ∃ (G : Grammar A Unit) (P : Finset (Unit × Rule A Unit)), (∀ x, x ∈ G.rules ↔ x ∈ P) ∧ Trim G ∧
      (∀ X, G.fan X ≤ 1) ∧ lang G = K := by
  classical
  let rl : List A → Unit × Rule A Unit := fun w => ((), ⟨0, fun _ => (), [w.map Sum.inl]⟩)
  let G : Grammar A Unit := {
    fan := fun _ => 1
    fan_pos := fun _ => Nat.one_pos
    start := ()
    start_fan := rfl
    rules := rl '' K
    rows := by rintro X r ⟨w, _, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    bound := by
      rintro X r ⟨w, _, h⟩ p hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [vars_literal] at hp
    ordered := by
      rintro X r ⟨w, _, h⟩ i hi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact absurd hi (Nat.not_lt_zero i) }
  have hder : ∀ w ∈ K, Der G () [w] := by
    intro w hw
    have := Der.node (G := G) (r := (rl w).2) ⟨w, hw, rfl⟩ (fun _ => [])
      fun i hi => absurd hi (Nat.not_lt_zero i)
    simpa [rl, Rule.eval, spell_literal] using this
  refine ⟨G, hK.toFinset.image rl, fun x => ?_, ⟨fun _ => ⟨_, .root⟩, fun _ => ?_⟩, fun _ => le_rfl, ?_⟩
  · simp only [mem_image, Set.Finite.mem_toFinset]; rfl
  · obtain ⟨w, hw⟩ := hne; exact ⟨_, hder w hw⟩
  · ext w
    constructor
    · intro h
      have h : Der G () [w] := h
      generalize hy : [w] = y at h
      cases h with
      | node hr ys _ =>
        obtain ⟨v, hv, e⟩ := hr
        obtain ⟨_, rfl⟩ := Prod.mk.inj e
        have : w = v := by simpa [Rule.eval, spell_literal] using hy
        rw [this]; exact hv
    · exact fun h => hder w h

/-- Section 2.4: for fan-out two and one hole the class is not identifiable, for every typing. -/
theorem two_one_not_identifiable {S : Type} [Semigroup S] (s : PosWord (Fin 5) →ₙ* S) {H : Type}
    (learner : List (Word (Fin 5)) → H) (lan : H → Set (Word (Fin 5))) :
    ¬ ∀ L ∈ Cls s 2 1, TxtExOn learner lan (words L) := by
  intro hAll
  haveI : Countable (Word (Fin 5)) := inferInstanceAs (Countable (List (Fin 5)))
  letI : Encodable (Word (Fin 5)) := Encodable.ofCountable _
  refine Examples.ThreeBlocks.not_learnable learner lan ?_ (Star.lang_eq ▸ hAll _ (Star.mem_cls s))
  intro F hF hfin hne
  let K : Set (List (Fin 5)) := {w | FreeMonoid.ofList w ∈ F}
  have hKF : words K = F := rfl
  have hK : K.Finite := (hfin.image FreeMonoid.toList).subset fun w hw => ⟨FreeMonoid.ofList w, hw, rfl⟩
  obtain ⟨G, P, h1, h2, h3, h4⟩ := finite_presentation hK (hne.imp fun _ h => h)
  rw [← hKF]
  exact hAll K ⟨Star.one_hole s (hKF ▸ hF), Unit, inferInstance, G, P, h1, h2,
    fun X => (h3 X).trans (by decide), h4⟩

/-- The table of the conclusion, for the typing by the set of letters: all four inclusions are strict,
C_{1,1} and C_{2,2} are incomparable, and TC(s) fails. -/
theorem conclusion_table (I : MinimalIdeal Examples.Crossing.Contents) :
    let C := Cls Examples.Crossing.contentTyping
    C 1 2 ⊂ C 2 2 ∧ C 1 1 ⊂ C 2 1 ∧ C 2 2 ⊂ C 2 1 ∧ C 1 2 ⊂ C 1 1 ∧
      ¬ C 1 1 ⊆ C 2 2 ∧ ¬ C 2 2 ⊆ C 1 1 ∧ ¬ FibreCondition I Examples.Crossing.contentTyping := by
  intro C
  have m {f f' h h' : ℕ} (a : f ≤ f') (b : h' ≤ h) : C f h ⊆ C f' h' := cls_mono a b
  refine ⟨⟨m (by omega) le_rfl, fun h => Cross.not_mem_cls 2 (h (Cross.mem_cls 2))⟩,
    ⟨m (by omega) le_rfl, fun h => Cross.not_mem_cls 1 (h (Cross.mem_cls 1))⟩,
    ⟨m le_rfl (by omega), fun h => Twin.not_mem_cls 2 2 le_rfl (h (Twin.mem_cls 2 (by omega)))⟩,
    ⟨m le_rfl (by omega), fun h => Twin.not_mem_cls 1 2 le_rfl (h (Twin.mem_cls 1 le_rfl))⟩,
    fun h => Twin.not_mem_cls 2 2 le_rfl (h (Twin.mem_cls 1 le_rfl)),
    fun h => Cross.not_mem_cls 1 (h (Cross.mem_cls 2)), fun h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := Examples.Crossing.crossing_bad_fibre I
  exact h3 (h _ h1 h2)

/-! ### MIX is not context-free -/

/-- The words over a, b, c with equally many a, b and c. -/
def mixList : Set (List (Fin 3)) := {w | w.count 0 = w.count 1 ∧ w.count 1 = w.count 2}

theorem mix_not_context_free {N : Type*} [Fintype N] (C : GeneralCFG N (Fin 3)) :
    C.lang ≠ words mixList := by
  intro hC
  obtain ⟨r, hr, hP⟩ := CFGPumping.finite_cfg_pumping C
  let w : List (Fin 3) := List.replicate r 0 ++ (List.replicate r 1 ++ List.replicate r 2)
  have hsort : w.Pairwise (· ≤ ·) := by
    simp only [w, List.pairwise_append, List.pairwise_replicate, List.mem_append, List.mem_replicate]
    refine ⟨by simp, ⟨by simp, by simp, ?_⟩, ?_⟩
    · rintro a ⟨_, rfl⟩ b ⟨_, rfl⟩; decide
    · rintro a ⟨_, rfl⟩ b (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> decide
  have c0 : w.count 0 = r := by simp [w, List.count_append, List.count_replicate]
  have c1 : w.count 1 = r := by simp [w, List.count_append, List.count_replicate]
  have c2 : w.count 2 = r := by simp [w, List.count_append, List.count_replicate]
  have hw : FreeMonoid.ofList w ∈ C.lang := by
    rw [hC]; exact ⟨by rw [FreeMonoid.toList_ofList, c0, c1], by rw [FreeMonoid.toList_ofList, c1, c2]⟩
  obtain ⟨u, v, x, y, z, hE, hshort, hdel, hkeep⟩ := hP w hw (by simp [w])
  have h0 := hkeep 0
  rw [hC] at h0
  obtain ⟨p1, p2⟩ : (u ++ x ++ z).count 0 = (u ++ x ++ z).count 1 ∧
      (u ++ x ++ z).count 1 = (u ++ x ++ z).count 2 := by
    have h0 : u ++ (List.replicate 0 v).flatten ++ x ++ (List.replicate 0 y).flatten ++ z ∈ mixList := h0
    simpa [mixList] using h0
  have cnt : ∀ a : Fin 3, w.count a = (u ++ x ++ z).count a + (v ++ y).count a := by
    intro a; rw [hE]; simp [List.count_append]; omega
  have d0 := cnt 0
  have d1 := cnt 1
  have d2 := cnt 2
  -- the deleted part contains equally many of each letter, hence all three
  have hpos : 0 < (v ++ y).count 0 := by
    obtain ⟨a, l, h⟩ := List.exists_cons_of_ne_nil hdel
    have : 0 < (v ++ y).count a := List.count_pos_iff.mpr (by rw [h]; simp)
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl <;> omega
  have hpos2 : 0 < (v ++ y).count 2 := by omega
  set m := v ++ x ++ y with hm
  have hm0 : 0 ∈ m := by
    have := List.count_pos_iff.mp hpos
    simp only [hm, List.mem_append] at this ⊢; tauto
  have hm2 : 2 ∈ m := by
    have := List.count_pos_iff.mp hpos2
    simp only [hm, List.mem_append] at this ⊢; tauto
  rw [hE] at hsort
  have s1 := List.pairwise_append.mp hsort
  have s2 := List.pairwise_append.mp s1.1
  -- all letters b lie in the middle part
  have hu : u.count 1 = 0 := List.count_eq_zero.mpr fun h => by
    exact absurd (s2.2.2 1 h 0 hm0) (by decide)
  have hz : z.count 1 = 0 := List.count_eq_zero.mpr fun h => by
    exact absurd (s1.2.2 2 (List.mem_append_right _ hm2) 1 h) (by decide)
  have h1 : m.count 1 = r := by
    rw [← c1, hE]; simp only [List.count_append]; rw [hu, hz]; omega
  have h2 : m.count 0 + m.count 1 ≤ m.length := by
    have := List.length_eq_countP_add_countP (l := m) (fun a => a == 1)
    have h3 : m.count 0 ≤ m.countP fun a => decide (¬ (a == 1) = true) :=
      List.countP_mono_left fun a _ h => by
        have : a = 0 := by simpa using h
        subst this; decide
    simp only [List.count] at *
    omega
  have h3 : 0 < m.count 0 := List.count_pos_iff.mpr hm0
  omega

end P13.Printed
