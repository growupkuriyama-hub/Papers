import P13.GeneralFanOne

/-! Theorems 2.7 and 2.9 of the edition of 28 December 2026 in the printed scope:
presentations are arbitrary trim MCFGs. -/
namespace P13.General

open Finset P11 P11.FixedTyping P11.FixedTyping.DirectWordRec P13.TupleContext P13.MainEvidence
open P13.Observation P13.Completion P13.Lower P13.OriginalThickness
open P13.MCFG.TupleLearning.NativeLearner P13.NativeUnrestrictedOperator

/-! ### Good presentations are presentations -/

section Embed
variable {A N : Type*} {G : CountedMCFG A N}

/-- A tuple as a list. -/
def asList {d : ℕ} (x : Tuple A d) : Tup A := List.ofFn fun i => (x i).val.toList

theorem spell_conv {k : ℕ} {arity : Fin k → ℕ} {xs : ∀ j, Tuple A (arity j)} {ys : ℕ → Tup A}
    (h : ∀ j : Fin k, ys j = asList (xs j)) (l : List (MCFG.Symbol A arity)) :
    (P13.MCFG.spell xs l).toList = General.spell ys (l.map (back Fin.val)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [P13.MCFG.spell_cons, FreeMonoid.toList_mul, ih]
    rcases a with a | v
    · rfl
    · have : comp (ys v.1) v.2.val = (xs v.1 v.2).val.toList := by
        rw [h]; simp [comp, asList, List.getElem?_eq_getElem]
      simp only [List.map_cons, back, General.spell, this]
      rfl

def conv {fan : N → ℕ} {X : N} (q : MCFG.Shape A N fan X) : Rule A N where
  rank := q.rank
  child i := if h : i < q.rank then q.child ⟨i, h⟩ else X
  body := List.ofFn fun i => (q.template.body i).map (back Fin.val)

theorem conv_child {fan : N → ℕ} {X : N} (q : MCFG.Shape A N fan X) (j : Fin q.rank) :
    (conv q).child j.val = q.child j := by simp [conv]

theorem conv_flatten {fan : N → ℕ} {X : N} (q : MCFG.Shape A N fan X) :
    (conv q).body.flatten = (List.ofFn q.template.body).flatten.map (back Fin.val) := by
  rw [List.map_flatten, List.map_ofFn]; rfl

/-- A good presentation read as a presentation. -/
def embed (G : CountedMCFG A N) (hG : G.grammar.Good) : Grammar A N where
  fan := G.grammar.fan
  fan_pos := G.grammar.fan_pos
  start := G.start
  start_fan := G.rootFan
  rules := {x | ∃ X, ∃ q ∈ G.grammar.rules X, x = (X, conv q)}
  rows := by
    rintro X r ⟨Y, q, _, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp [conv]
  bound := by
    rintro X r ⟨Y, q, _, he⟩ p hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [conv_flatten, vars_back] at hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    exact v.1.isLt
  ordered := by
    rintro X r ⟨Y, q, hq, he⟩ i hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hi' : i < q.rank := hi
    have h := (hG X q hq).1 ⟨i, hi'⟩
    rw [conv_flatten, vars_back, List.filter_map]
    have e : ((fun p : ℕ × ℕ => decide (p.1 = i)) ∘ backVar Fin.val) =
        fun v : MCFG.Var (fun j => G.grammar.fan (q.child j)) =>
          decide (v.1 = (⟨i, hi'⟩ : Fin q.rank)) := by
      funext v; simp [backVar, Fin.ext_iff]
    rw [e, h, List.map_ofFn]
    have hc : (conv q).child i = q.child ⟨i, hi'⟩ := conv_child q ⟨i, hi'⟩
    rw [hc]
    apply List.ext_getElem (by simp)
    intro n _ _
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rfl

variable {hG : G.grammar.Good}

theorem conv_eval {X : N} (q : MCFG.Shape A N G.grammar.fan X)
    (xs : ∀ j, Tuple A (G.grammar.fan (q.child j))) {ys : ℕ → Tup A}
    (h : ∀ j : Fin q.rank, ys j = asList (xs j)) :
    (conv q).eval ys = asList (q.template.eval xs) := by
  simp only [Rule.eval, conv, List.map_ofFn, asList]
  congr 1
  funext i
  exact (spell_conv h _).symm

theorem tree_der : ∀ {X : N} (t : MCFG.Tree G.grammar X), Der (embed G hG) X (asList t.eval)
  | X, .node q hq kids => by
    let ys : ℕ → Tup A := fun i => if h : i < q.rank then asList (kids ⟨i, h⟩).eval else []
    have hy : ∀ j : Fin q.rank, ys j = asList (kids j).eval := fun j => by simp [ys]
    have : Der (embed G hG) X ((conv q).eval ys) := .node (G := embed G hG) ⟨X, q, hq, rfl⟩ ys (by
      intro i hi
      have hi' : i < q.rank := hi
      rw [conv_child q ⟨i, hi'⟩, hy ⟨i, hi'⟩]
      exact tree_der (kids ⟨i, hi'⟩))
    rw [conv_eval q _ hy] at this
    exact this

theorem der_tree {X : N} {y : Tup A} (h : Der (embed G hG) X y) :
    ∃ t : MCFG.Tree G.grammar X, y = asList t.eval := by
  induction h with
  | @node X r hr ys _ ih =>
    obtain ⟨Y, q, hq, he⟩ := hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have : ∀ j : Fin q.rank, ∃ t : MCFG.Tree G.grammar (q.child j), ys j = asList t.eval := by
      intro j
      have := ih j.val j.isLt
      rwa [conv_child] at this
    choose kids hk using this
    exact ⟨.node q hq kids, conv_eval q _ hk⟩

theorem asList_one {d : ℕ} (hd : d = 1) (x : Tuple A d) :
    asList x = [(x (Fin.cast hd.symm 0)).val.toList] := by
  subst hd; simp [asList]

theorem embed_lang : words (lang (embed G hG)) = G.lang := by
  ext w
  constructor
  · intro hw
    obtain ⟨t, ht⟩ := der_tree hw
    rw [asList_one G.rootFan] at ht
    exact ⟨t, FreeMonoid.toList.injective (List.cons.inj ht).1.symm⟩
  · rintro ⟨t, rfl⟩
    have := tree_der (hG := hG) t
    rwa [asList_one G.rootFan] at this

theorem total_asList {d : ℕ} (x : Tuple A d) : total (asList x) = totalLength x := by
  simp only [total, asList, List.map_ofFn, totalLength]; rfl

theorem uses_context {X Y : N} {r : MCFG.Shape A N G.grammar.fan X} {t : MCFG.Tree G.grammar Y}
    (h : MCFG.Uses r t) : ∀ vs, Ctx (embed G hG) Y vs → ∃ us ys, Ctx (embed G hG) X us ∧
      (∀ i < (conv r).rank, Der (embed G hG) ((conv r).child i) (ys i)) ∧
      fill us ((conv r).eval ys) = fill vs (asList t.eval) := by
  induction h with
  | root hr kids =>
    intro vs hv
    let ys : ℕ → Tup A := fun i => if h : i < r.rank then asList (kids ⟨i, h⟩).eval else []
    have hy : ∀ j : Fin r.rank, ys j = asList (kids j).eval := fun j => by simp [ys]
    refine ⟨vs, ys, hv, ?_, by rw [conv_eval r _ hy]; rfl⟩
    intro i hi
    have hi' : i < r.rank := hi
    rw [conv_child r ⟨i, hi'⟩, hy ⟨i, hi'⟩]
    exact tree_der _
  | @down Y q hq kids i _ ih =>
    intro vs hv
    let ys : ℕ → Tup A := fun i => if h : i < q.rank then asList (kids ⟨i, h⟩).eval else []
    have hy : ∀ j : Fin q.rank, ys j = asList (kids j).eval := fun j => by simp [ys]
    have hmem : (Y, conv q) ∈ (embed G hG).rules := ⟨Y, q, hq, rfl⟩
    have hk : ∀ j < (conv q).rank, Der (embed G hG) ((conv q).child j) (ys j) := by
      intro j hj
      have hj' : j < q.rank := hj
      rw [conv_child q ⟨j, hj'⟩, hy ⟨j, hj'⟩]
      exact tree_der _
    have hc := Ctx.step hv hmem (i := i.val) i.isLt ys fun j hj _ => hk j hj
    rw [conv_child] at hc
    obtain ⟨us, zs, h1, h2, h3⟩ := ih _ hc
    refine ⟨us, zs, h1, h2, h3.trans ?_⟩
    rw [← hy i, fill_down hmem i.isLt hv.length ys (hk i i.isLt).length, Function.update_eq_self,
      conv_eval q _ hy]
    rfl

variable [Fintype N]

open Classical in
noncomputable def embedTable (G : CountedMCFG A N) : Finset (N × Rule A N) :=
  G.ruleTable.image fun x => (x.1, conv x.2)

theorem letters_vars_length {k : ℕ} {arity : Fin k → ℕ} (l : List (MCFG.Symbol A arity)) :
    l.length = MCFG.letters l + (MCFG.readVars l).length := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with a | v <;> simp [MCFG.letters, MCFG.readVars, ih] <;> omega

theorem embed_size : size (embedTable G) ≤ G.g := by
  classical
  refine le_trans (Nat.add_le_add_left (Finset.sum_image_le_of_nonneg
    (g := fun x : MCFG.FanOne.RuleId G.grammar => (x.1, conv x.2)) fun _ _ => Nat.zero_le _) _) ?_
  refine le_trans (Nat.add_le_add_left (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) _)
    (le_max_right 1 _)
  simp only [conv_flatten, List.length_map, MCFG.FanOne.ruleCost, letters_vars_length]
  simp only [conv]; omega

theorem embed_presents {A S : Type} [Semigroup S] {G : CountedMCFG A N} {s : PosWord A →ₙ* S}
    {T f h : ℕ} (hA : Admitted s G T f h) :
    Presents s f h (embed G hA.1) (embedTable G) T := by
  classical
  obtain ⟨hG, hF, hAll, hT0, hT, hSub⟩ := hA
  have huse : ∀ X (q : MCFG.Shape A N G.grammar.fan X), q ∈ G.grammar.rules X →
      ∃ us ys, Ctx (embed G hG) X us ∧
        (∀ i < (conv q).rank, Der (embed G hG) ((conv q).child i) (ys i)) ∧
        (fill us ((conv q).eval ys)).length ≤ T := by
    intro X q hq
    obtain ⟨t, h1, h2⟩ := hT X q hq
    obtain ⟨us, ys, h3, h4, h5⟩ := uses_context (hG := hG) h1 _ .root
    refine ⟨us, ys, h3, h4, ?_⟩
    rw [h5, length_fill (by
      change 2 = _
      simp [asList, show G.grammar.fan G.start = 1 from G.rootFan]), total_asList]
    simpa [total] using h2
  refine ⟨⟨fun X => ?_, fun X => ?_⟩, ?_, hF, ⟨hT0, ?_⟩, by rw [embed_lang]; exact hSub⟩
  · obtain ⟨q, hq⟩ := hAll X
    obtain ⟨us, _, h, _⟩ := huse X q hq
    exact ⟨us, h⟩
  · obtain ⟨q, hq⟩ := hAll X
    obtain ⟨_, ys, _, h, _⟩ := huse X q hq
    exact ⟨_, .node (G := embed G hG) ⟨X, q, hq, rfl⟩ ys h⟩
  · rintro ⟨X, r⟩
    constructor
    · rintro ⟨Y, q, hq, he⟩
      exact mem_image.mpr ⟨⟨Y, q⟩, (G.exactRules _).mpr hq, he.symm⟩
    · intro h
      obtain ⟨⟨Y, q⟩, hq, he⟩ := mem_image.mp h
      exact ⟨Y, q, (G.exactRules _).mp hq, he.symm⟩
  · rintro X r ⟨Y, q, hq, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact huse _ q hq

end Embed

/-! ### Targets -/

variable {A S : Type} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]

local instance : DecidableEq (Word A) := wordListDecEq

/-- The class of targets of Section 2: languages of trim MCFGs of fan-out at most f, of any
rank, that satisfy the substitutability condition up to h holes. -/
def IsTarget (s : PosWord A →ₙ* S) (f h : ℕ) (L : Set (Word A)) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
    Presents s f h G P t ∧ words (lang G) = L

/-- One operator for each f and h: words for fan-out one, enlarged data otherwise. -/
def mainOperator (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0 < f) (alphabet : List A) : Operator A :=
  if f = 1 then
    ⟨OrdinaryCode A f, ordinaryCode hf s 2, codeLanguage, fun K w => ordinaryAccepts hf s K 2 w,
      ordinaryCode_correct hf s 2⟩
  else
    ⟨OrdinaryCode A f, uncappedCode hf s alphabet, codeLanguage, uncappedAccepts hf s alphabet,
      uncappedAccepts_exact hf s alphabet⟩

/-- Proposition 3.9 for MCFGs of fan-out one, with the same operator for all h. -/
theorem word_samples (s : PosWord A →ₙ* S) (onto : Function.Surjective s) {h : ℕ} (hh : 0 < h)
    (ok : 2 ≤ h ∨ RestrictedFibreCondition Set.univ s) :
    ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Presents s 1 h G P t → ∃ F : Finset (Word A),
        OperatorTexts.Characteristic (ordinaryCode (f := 1) Nat.one_pos s 2) codeLanguage
          (words (lang G)) F ∧ F.card ≤ c * size P ∧ cost F ≤ c*(size P + t + 1)^d := by
  classical
  obtain ⟨c, D, hS⟩ := BinaryPresentation.one_word_operator s onto hh ok
  refine ⟨c+1, D, ?_⟩
  intro N _ G P t hP
  have hF : ∀ X, G.fan X = 1 := fun X => le_antisymm (hP.fan X) (G.fan_pos X)
  have hL := lang_toCFG hP.table hF
  have hsz : (toCFG G P).presentationSize ≤ size P := size_toCFG
  have h1 := one_le_size G P
  have hpow : 1 ≤ (size P + t + 1)^D := Nat.one_le_pow _ _ (by omega)
  by_cases hne : (words (lang G) \ {1}).Nonempty
  · obtain ⟨F, f1, f2, f3, f4⟩ := hS (toCFG G P) G.start t rfl (thickness_toCFG hP.table hF hP.thick)
      (hL ▸ hne) (hL ▸ hP.sub)
    rw [hL] at f1 f2
    refine ⟨F, ⟨f1, fun K hK hKL => ?_⟩, ?_, ?_⟩
    · rw [← f2 K hK hKL]
      ext w
      exact (WordOperator.word_iff_native (R := 2) le_rfl w).symm
    · exact f3.trans (Nat.mul_le_mul (Nat.le_succ _) hsz)
    · exact f4.trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (by omega) _))
  · have hone : words (lang G) = {1} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
      · obtain ⟨w, hw⟩ := trim_nonempty hP.trim
        by_cases h0 : (FreeMonoid.ofList w : Word A) = 1
        · rw [← h0]; exact hw
        · exact (hne ⟨FreeMonoid.ofList w, hw, h0⟩).elim
      · intro w hw
        by_contra h0
        exact hne ⟨w, hw, h0⟩
    refine ⟨{1}, ⟨by rw [hone]; simp, fun K hK hKL => ?_⟩, ?_, ?_⟩
    · have hv := ordinaryCode_valid (f := 1) Nat.one_pos s 2 hh K _ hP.sub hKL
      refine Set.Subset.antisymm hv.2 ?_
      rw [hone]
      rintro _ rfl
      exact hv.1 (hK (Finset.mem_singleton_self _))
    · simpa using Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le c)) h1
    · have : cost ({1} : Finset (Word A)) = 1 := by simp [cost]
      rw [this]
      exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le c)) hpow

/-- Theorem 2.7(a) in the printed scope. The operator is computable, fixed before the
target, and sound on every target; every target has a characteristic sample of polynomial cost. -/
theorem evidence_upper (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h) (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (ok : 2 ≤ h ∨ FibreCondition I s) :
    (mainOperator s hf alphabet).valid s h ∧
    ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Presents s f h G P t → ∃ F : Finset (Word A),
        OperatorTexts.Characteristic (mainOperator s hf alphabet).build
          (mainOperator s hf alphabet).lang (words (lang G)) F ∧
        cost F ≤ c*(size P + t + 1)^d := by
  by_cases h1 : f = 1
  · subst h1
    simp only [mainOperator, if_true]
    refine ⟨ordinaryCode_valid hf s 2 hfh, ?_⟩
    obtain ⟨c, d, hS⟩ := word_samples s onto hfh (ok.imp_right (all_tests_iff_paper11 I s).mpr)
    refine ⟨c, d, fun G P t hP => ?_⟩
    obtain ⟨F, f1, _, f2⟩ := hS G P t hP
    exact ⟨F, f1, f2⟩
  · have e : mainOperator s hf alphabet = ⟨OrdinaryCode A f, uncappedCode hf s alphabet,
        codeLanguage, uncappedAccepts hf s alphabet, uncappedAccepts_exact hf s alphabet⟩ := if_neg h1
    rw [e]
    refine ⟨uncappedCode_valid hf s alphabet all hfh (by omega), ?_⟩
    obtain ⟨c, d, hS⟩ := reduced_samples s hf hfh (by omega) alphabet all
    refine ⟨c, d, fun G P t hP => ?_⟩
    obtain ⟨F, f1, _, f2⟩ := hS G P t hP
    exact ⟨F, f1, f2⟩

omit [Fintype A] [DecidableEq A] [DecidableEq S] in
/-- Theorem 2.7(b) in the printed scope: success is required for all targets, with
arbitrary presentations. The hard targets have good presentations of rank two. -/
theorem evidence_lower [Encodable (Word A)] (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h)
    (bad : ¬(2 ≤ h ∨ FibreCondition I s)) :
    ∃ b : ℕ, ∀ n > 0, ∃ (N : Type) (_ : Fintype N) (G : Grammar A N) (P : Finset (N × Rule A N))
      (t : ℕ) (w : Word A),
      Presents s f h G P t ∧ (∀ X, G.fan X = 1) ∧ (∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ 2) ∧
      size P + t + 1 ≤ b*n ∧ w ∈ words (lang G) ∧ 2^n ≤ w.length ∧
      (∀ v ∈ words (lang G), extendTyping s v = extendTyping s w → v = w) ∧
      (∀ {H : Type} (op : Finset (Word A) → H) (lan : H → Set (Word A)),
        (∀ L, IsTarget s f h L → ∃ F, OperatorTexts.Characteristic op lan L F) →
        ∀ F, OperatorTexts.Characteristic op lan (words (lang G)) F → w ∈ F) ∧
      (∀ {H : Type} (hyp : List (Word A) → H) (lan : H → Set (Word A)),
        (∀ L, IsTarget s f h L → TxtExOn hyp lan L) →
        ∀ q, SemanticLock hyp lan (words (lang G)) q → w ∈ q) := by
  have h1 : h = 1 := by
    by_contra hne
    exact bad (Or.inl (by omega))
  have f1 : f = 1 := by omega
  subst h1
  subst f1
  have hT : ∀ L, RankTwoPresentation s L → IsTarget s 1 1 L := by
    rintro L ⟨N, hN, G, T, hA, _, rfl⟩
    exact ⟨N, hN, embed G hA.1, embedTable G, T, embed_presents hA, embed_lang⟩
  obtain ⟨e, b, hFam⟩ := diagonal_required_word I s onto fun hh => bad (Or.inr hh)
  refine ⟨b, fun n hn => ?_⟩
  obtain ⟨G, T, w, hAdm, hR, hSize, hw, hType, hLen, hOnly, hOp, hLearn, _⟩ := hFam n hn
  refine ⟨_, inferInstance, embed G hAdm.1, embedTable G, T, w, embed_presents hAdm,
    fun X => le_antisymm (hAdm.2.1 X) (G.grammar.fan_pos X), fun X ρ hρ => (by
      obtain ⟨Y, q, hq, he⟩ := hρ
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hR _ q hq),
    (Nat.add_le_add_right (Nat.add_le_add_right embed_size _) _).trans hSize, ?_⟩
  rw [embed_lang]
  refine ⟨hw, hLen, ?_, ?_, ?_⟩
  · intro v hv ht
    have hv1 : v ≠ 1 := by
      rintro rfl
      rw [map_one, hType] at ht
      exact WithOne.one_ne_coe ht
    have hw1 : w ≠ 1 := by
      rintro rfl
      rw [map_one] at hType
      exact WithOne.one_ne_coe hType
    have hsv : s ⟨v, hv1⟩ = e :=
      WithOne.coe_inj.mp ((extendTyping_pos s ⟨v, hv1⟩).symm.trans (ht.trans hType))
    have hsw : s ⟨w, hw1⟩ = e :=
      WithOne.coe_inj.mp ((extendTyping_pos s ⟨w, hw1⟩).symm.trans hType)
    have hOne : PositiveWordSubst G.lang s := fun h hs =>
      (subAt_one_iff s G.lang).mp (hAdm.2.2.2.2.2 1 (by decide) (by decide)) h hs
    exact hOnly ⟨v, hv1⟩ hsv (hOne (x := ⟨v, hv1⟩) (y := ⟨w, hw1⟩) (hsv.trans hsw.symm)
      ⟨1, 1, by simpa using hv, by simpa using hw⟩)
  · intro H op lan hAll F hF
    exact hOp (OperatorTexts.setOp op) lan (fun L hL => by
      obtain ⟨Q, hQ⟩ := hAll L (hT L hL)
      exact ⟨Q, (OperatorTexts.char_sample_iff op lan).mp hQ⟩) F
        ((OperatorTexts.char_sample_iff op lan).mp hF)
  · intro H hyp lan hAll q hq
    exact hLearn hyp lan (fun L hL => hAll L (hT L hL)) q hq

/-! ### Theorem 2.9 -/

/-- Partial words in the older format. -/
def atoms (Q : List (A ⊕ S)) : List (Atom A S) := Q.map fun
  | Sum.inl a => .letter a
  | Sum.inr t => .slot {t}

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem realizes_iff (s : PosWord A →ₙ* S) : ∀ (Q : List (A ⊕ S)) (w : Word A),
    Realizes s (atoms Q) w ↔ PFits s Q w.toList
  | [], w => by
    constructor
    · intro h
      cases h
      rfl
    · intro h
      have : w = 1 := FreeMonoid.toList.injective h
      rw [this]; exact .nil
  | Sum.inl a :: Q, w => by
    constructor
    · intro h
      cases h with
      | letter _ h => exact ⟨_, rfl, (realizes_iff s Q _).mp h⟩
    · rintro ⟨v, hv, h⟩
      have : w = FreeMonoid.of a * FreeMonoid.ofList v := FreeMonoid.toList.injective hv
      rw [this]
      exact .letter a ((realizes_iff s Q (FreeMonoid.ofList v)).mpr h)
  | Sum.inr t :: Q, w => by
    constructor
    · intro h
      cases h with
      | slot _ v hv h => exact ⟨v, _, rfl, hv, (realizes_iff s Q _).mp h⟩
    · rintro ⟨u, v, hv, hu, h⟩
      have : w = u.val * FreeMonoid.ofList v := FreeMonoid.toList.injective hv
      rw [this]
      exact .slot _ u hu ((realizes_iff s Q (FreeMonoid.ofList v)).mpr h)

/-- Theorem 2.9 in the printed scope. -/
theorem completion_upper (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h)
    (ok : 2 ≤ h ∨ FibreCondition I s) :
    ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Presents s f h G P t → ∀ Q : List (A ⊕ S), (∃ w ∈ lang G, PFits s Q w) →
        ∃ w ∈ lang G, PFits s Q w ∧ w.length ≤ c*(size P + t + Q.length + 1)^d := by
  classical
  by_cases h2 : 2 ≤ h
  · obtain ⟨c, d, hc⟩ := short_completions s hfh h2
    exact ⟨c, d, fun G P t hP => hc G P t hP.trim hP.table hP.fan hP.thick hP.sub⟩
  obtain rfl : h = 1 := by omega
  obtain rfl : f = 1 := by omega
  obtain ⟨c, d, hc⟩ := EditionDec28.completion_upper I s onto Nat.one_pos le_rfl ok
  refine ⟨c*200^d, 2*d, ?_⟩
  intro N _ G P t hP Q ⟨w, hw, hwQ⟩
  by_cases h0 : w = []
  · exact ⟨w, hw, hwQ, by simp [h0]⟩
  have hF : ∀ X, G.fan X = 1 := fun X => le_antisymm (hP.fan X) (G.fan_pos X)
  have hL := lang_toCFG hP.table hF
  have hw0 : (FreeMonoid.ofList w : Word A) ≠ 1 := ofList_ne h0
  have hne : ((toCFG G P).lang \ {1}).Nonempty := ⟨FreeMonoid.ofList w, by rw [hL]; exact hw, hw0⟩
  obtain ⟨V, _, B, start, hStart, hLang, hReach, hShort, hV, _, hg⟩ :=
    BinaryPresentation.binary_form (toCFG G P) (init := G.start) rfl
      (thickness_toCFG hP.table hF hP.thick) hne
  have hAdm := BinaryPresentation.presentation_admitted s hStart hP.thick.1 hReach hShort
    (hLang ▸ BinaryPresentation.positive_promised s (hL ▸ hP.sub))
  have hBl : (BinaryPresentation.presentation B start).lang = words (lang G) \ {1} := by
    rw [BinaryPresentation.presentation_lang hStart, hLang, hL]
  obtain ⟨v, v1, v2, v3⟩ := hc (BinaryPresentation.presentation B start) _ (atoms Q) hAdm (by
      intro B hB
      obtain ⟨q, _, hq⟩ := List.mem_map.mp hB
      rcases q with a | e
      · simp at hq
      · simp only [Atom.slot.injEq] at hq
        exact ⟨e, hq⟩)
    ⟨FreeMonoid.ofList w, by rw [hBl]; exact ⟨hw, hw0⟩, (realizes_iff s Q _).mpr hwQ⟩
  rw [hBl] at v1
  refine ⟨v.toList, v1.1, (realizes_iff s Q v).mp v2, v3.trans ?_⟩
  have hsz : (toCFG G P).presentationSize ≤ size P := size_toCFG
  have hal : (atoms Q).length = Q.length := by simp [atoms]
  rw [hal, mul_assoc, pow_mul, ← mul_pow]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  set x := size P + t + Q.length + 1
  have hV' : (Fintype.card V + 2) * t ≤ (10*x)*x := Nat.mul_le_mul (by omega) (by omega)
  have hx : x ≤ x*x := Nat.le_mul_self x
  have hg' : (BinaryPresentation.presentation B start).g ≤ 152*x := hg.trans (by omega)
  have e1 : (10*x)*x = 10*(x*x) := by ring
  have e2 : 200*x^2 = 200*(x*x) := by ring
  omega

/-! ### Slots for the empty word, and the results for one hole -/

/-- Drop the slots that ask for the empty word. -/
def dropOnes : List (A ⊕ WithOne S) → List (A ⊕ S)
  | [] => []
  | Sum.inl a :: Q => Sum.inl a :: dropOnes Q
  | Sum.inr none :: Q => dropOnes Q
  | Sum.inr (some t) :: Q => Sum.inr t :: dropOnes Q

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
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
      exact ⟨⟨_, ofList_ne hne⟩, v, rfl,
        WithOne.coe_inj.mp ((ofHom_pos s (ofList_ne hne)).symm.trans hu), hv⟩
    · rintro ⟨u, v, rfl, rfl, hv⟩
      exact ⟨_, v, rfl, extendTyping_pos s u, hv⟩

omit [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S] in
theorem dropOnes_length (Q : List (A ⊕ WithOne S)) : (dropOnes Q).length ≤ Q.length := by
  induction Q with
  | nil => exact le_rfl
  | cons q Q ih => rcases q with a | (_ | t) <;> simp only [dropOnes, List.length_cons] <;> omega

theorem all_completions (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h)
    (ok : 2 ≤ h ∨ FibreCondition I s) : ShortCompletions.{0} s f h := by
  obtain ⟨c, d, hc⟩ := completion_upper I s onto hf hfh ok
  refine ⟨c, d, ?_⟩
  intro N _ G P t hP Q ⟨w, h1, h2⟩
  obtain ⟨v, v1, v2, v3⟩ := hc G P t hP (dropOnes Q) ⟨w, h1, (fits_dropOnes s Q w).mp h2⟩
  refine ⟨v, v1, (fits_dropOnes s Q v).mpr v2, v3.trans ?_⟩
  have := dropOnes_length Q
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Corollary 3.6 in the printed scope. -/
theorem short_representatives (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h)
    (ok : 2 ≤ h ∨ FibreCondition I s) :
    ∃ ℓ : ℕ → ℕ, PolyB ℓ ∧ ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N))
      (t : ℕ), Presents s f h G P t → Nonempty (Names G (ofHom s) (ℓ (size P + t))) :=
  names_exist s hfh (all_completions I s onto hf hfh ok)

/-- Proposition 3.7 in the printed scope. -/
theorem fixed_rank_upper (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) {f h r : ℕ} (hf : 0 < f) (hfh : f ≤ h)
    (ok : 2 ≤ h ∨ FibreCondition I s) (hr1 : 1 ≤ r) :
    ∃ c₀ c d : ℕ, ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Presents s f h G P t → (∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r) →
      ∃ F : Finset (Word A), OperatorTexts.Characteristic (ordinaryCode hf s r) codeLanguage
          (words (lang G)) F ∧ F.card ≤ c₀ * size P ∧ cost F ≤ c*(size P + t + 1)^d :=
  fixed_rank_samples s hf hfh (all_completions I s onto hf hfh ok) hr1

omit [Fintype A] [Fintype S] [DecidableEq S] in
/-- The conservative learner of a sound operator identifies every target that has a
characteristic sample, and changes its grammar at most once after the sample has appeared. -/
theorem conservative_learner (op : Operator A) (s : PosWord A →ₙ* S) {f h : ℕ}
    (hV : op.valid s h) {L : Set (Word A)} (hL : IsTarget s f h L) {F : Finset (Word A)}
    (hF : OperatorTexts.Characteristic op.build op.lang L F) :
    TxtExOn (Conservative.learner op.build op.lang (op.build ∅)) op.lang L ∧
      ∀ t, IsText L t → ∀ n m, F ⊆ (textPrefix t n).toFinset → n < m →
        Conservative.learner op.build op.lang (op.build ∅) (textPrefix t (n+1)) ≠
          Conservative.learner op.build op.lang (op.build ∅) (textPrefix t n) →
        Conservative.learner op.build op.lang (op.build ∅) (textPrefix t (m+1)) =
          Conservative.learner op.build op.lang (op.build ∅) (textPrefix t m) := by
  have hEmpty : (∅ : Set (Word A)) ∈ {L : Set (Word A) | SubUpTo s L h} := by
    intro d _ _ x y _ hs
    obtain ⟨E, hE, _⟩ := hs
    exact (show False from hE).elim
  have hP : SubUpTo s L h := by
    obtain ⟨N, _, G, P, t, hP, rfl⟩ := hL
    exact hP.sub
  have h0 := OperatorTexts.operator_empty_language op.build op.lang hV hEmpty
  refine ⟨Conservative.identifies _ _ _ hV h0 hP hF, ?_⟩
  intro t ht n m hS hnm hne
  exact Conservative.at_most_one_change _ _ _ hF ht hS hnm hne

end P13.General
