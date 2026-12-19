import P13.NativeOrdinaryLinks

/-! Decode the tested ordinary rules back to the explicit printed
presentation. This keeps the exact output tuples, not just lengths. -/
namespace P13.MCFG.TupleLearning.NativeLearner

open P11.FixedTyping P13.TupleContext P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : Nat}
local instance nativeOrdinaryReverseWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

private def matchesPrinted (s : PosWord A →ₙ* S) (K : Finset (Word A)) (R : Nat)
    : (X : Label (pool K) f) → Tuple A (fan (pool K) X) → Prop
  | .inl _, _ => True
  | .inr ⟨_, x⟩, out => PrintedDerives s K R x.val out

set_option maxHeartbeats 1000000 in
private theorem tagged_matches_printed (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) (R : Nat) {q : TaggedRule (pool K) f}
    (hq : q ∈ compiledTable (pool K) s id K hf (ordinarySource K) R)
    (vs : ∀ j, Tuple A (fan (pool K) (q.2.child j)))
    (hs : ∀ j, matchesPrinted s K R (q.2.child j) (vs j)) :
    matchesPrinted s K R q.1 (q.2.template.eval vs) := by
  unfold compiledTable at hq
  rcases Finset.mem_union.mp hq with h | h
  · rcases Finset.mem_union.mp h with test | datum
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp test
      rcases a with ⟨⟨r, src, dst, p, x, ys⟩, hmem⟩
      have h := catalogue_sound (pool K) s id K (ordinarySource K) R
        ⟨r, src, dst, p, x, ys⟩ hmem
      obtain ⟨_, _, ht, E, _, _, _, hx, hz⟩ := (names_exact (pool K) s id K p x ys).mp h.2.2
      change PrintedDerives s K R x (p.val.eval vs)
      change ∀ j, PrintedDerives s K R (ys j) (vs j) at hs
      change E.fill x ∈ K at hx
      change E.fill (p.val.eval ys) ∈ K at hz
      by_cases he : x = p.val.eval ys
      · rw [he]
        exact .decomposition p ys vs E h.1 hz hs
      · exact .link E he ht hx hz (.decomposition p ys vs E h.1 hz hs)
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp datum
      trivial
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    trivial

private theorem native_tree_matches_printed (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) (R : Nat) {X : Label (pool K) f}
    (t : Tree (ordinary hf s K R).grammar X) :
    matchesPrinted s K R X t.eval := by
  induction t with
  | @node X q h kids ih =>
    exact tagged_matches_printed hf s K R (q := ⟨X, q⟩) h (fun i => (kids i).eval) ih

theorem native_named_decodes_printed (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) (R : Nat) {dst : Fin f}
    (x : Objects A f dst) (hx : ∀ i, (x i).val ∈ pool K)
    (t : Tree (ordinary hf s K R).grammar (named (pool K) dst x hx)) :
    PrintedDerives s K R x t.eval :=
  native_tree_matches_printed hf s K R t

omit [DecidableEq A] in
private theorem spell_literals {r : Nat} {a : Fin r → Nat}
    (xs : ∀ i, Tuple A (a i)) (ws : List A) :
    spell xs (ws.map Sum.inl) = FreeMonoid.ofList ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change FreeMonoid.of w * spell xs (ws.map Sum.inl) =
      FreeMonoid.of w * FreeMonoid.ofList ws
    rw [ih]

omit [DecidableEq A] in
private theorem vars_literals {r : Nat} {a : Fin r → Nat} (ws : List A) :
    readVars (ws.map (Sum.inl : A → Symbol A a)) = [] := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact ih

private def literalOperation (hf : 0 < f) (w : PosWord A) :
    Operation A 0 Fin.elim0 (root hf) := by
  let p : Rule A 1 (fun (i : Fin 0) => (Fin.elim0 i : Fin f).val + 1) := {
    body := fun _ => w.val.toList.map Sum.inl
    positive := fun _ h => w.property ((FreeMonoid.ofList_toList _).symm.trans
      (congrArg FreeMonoid.ofList (List.map_eq_nil_iff.mp h)))
    linear := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, enumerate, vars_literals]
      exact List.Perm.refl _ }
  refine ⟨p, (fun i => Fin.elim0 i), ?_⟩
  intro i pre suf v
  exact Fin.elim0 v.1

omit [DecidableEq A] [DecidableEq S] in
private theorem literal_printed (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) (R : Nat) (w : PosWord A) (hw : w.val ∈ K) :
    PrintedDerives s K R (dst := root hf) (fun _ => w) (fun _ => w) := by
  let p := literalOperation hf w
  have ev : p.val.eval (fun i => Fin.elim0 i) = fun _ => w := by
    funext j
    apply Subtype.ext
    change spell (fun i => Fin.elim0 i) (w.val.toList.map Sum.inl) = w.val
    rw [spell_literals, FreeMonoid.ofList_toList]
  let E : TupleContext A 1 := ⟨1, Fin.elim0, 1⟩
  have hFill : E.fill (p.val.eval (fun i => Fin.elim0 i)) ∈ K := by
    rw [ev, fill_one]
    simpa only [E, one_mul, mul_one] using hw
  have h := PrintedDerives.decomposition (s := s) (K := K) (R := R)
    p (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) E (Nat.zero_le _) hFill (fun i => Fin.elim0 i)
  simpa only [ev] using h

/-- The positive part of the printed start rules, with one link or
decomposition derivation at a name coming from the finite data. -/
def PrintedPositive (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) (R : Nat) (w : Word A) : Prop :=
  ∃ x y : PosWord A, x.val ∈ K ∧ y.val = w ∧
    PrintedDerives s K R (dst := root hf) (fun _ => x) (fun _ => y)

set_option maxHeartbeats 1600000 in
theorem ordinary_decodes_printed (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) (R : Nat) {w : Word A} (hw : w ∈ (ordinary hf s K R).lang) :
    PrintedPositive hf s K R w := by
  obtain ⟨t, he⟩ := hw
  cases t with
  | node q h kids =>
    change (⟨start (pool K), q⟩ : TaggedRule (pool K) f) ∈
      compiledTable (pool K) s id K hf (ordinarySource K) R at h
    rw [compiledTable, Finset.mem_union, Finset.mem_union] at h
    rcases h with (test | datum) | initial
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp test
      rcases a with ⟨⟨r, src, dst, p, x, ys⟩, hmem⟩
      have hc := congrArg Sigma.fst ha
      change Sum.inr _ = Sum.inl _ at hc
      contradiction
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp datum
      have hRule : (dataLiteral (pool K) (f := f) ⟨x.val, _⟩).2 = q :=
        eq_of_heq (Sigma.mk.inj_iff.mp hx).2
      subst q
      have hDatum := (Finset.mem_filter.mp x.property).1
      let z : PosWord A := ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
      refine ⟨z, z, hDatum, ?_, literal_printed hf s K R z hDatum⟩
      change spell (fun i => (kids i).eval) (x.val.toList.map Sum.inl) = w at he
      rwa [spell_literals, FreeMonoid.ofList_toList] at he
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp initial
      have hRule : (startLink (pool K) hf x.val _).2 = q :=
        eq_of_heq (Sigma.mk.inj_iff.mp hx).2
      subst q
      have hDatum : (x.val 0).val ∈ K := (Finset.mem_filter.mp x.property).2
      have hChild := native_tree_matches_printed hf s K R (kids (0 : Fin 1))
      change PrintedDerives s K R (dst := root hf) x.val (kids (0 : Fin 1)).eval at hChild
      have hOne (v : Tuple A 1) : (fun _ => v 0) = v := by
        funext i
        rw [show i = 0 from Subsingleton.elim ..]
      refine ⟨x.val 0, (kids (0 : Fin 1)).eval (0 : Fin 1), hDatum, ?_, ?_⟩
      · change ((kids (0 : Fin 1)).eval (0 : Fin 1)).val * 1 = w at he
        simpa only [mul_one] using he
      · exact (congrArg₂ (fun a b : Tuple A 1 =>
          PrintedDerives s K R (dst := root hf) a b)
          (hOne x.val) (hOne ((kids (0 : Fin 1)).eval))).mpr hChild

theorem ordinary_printed_positive_iff [Fintype A] (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) {R : Nat} (hR : 1 ≤ R) (w : Word A) :
    w ∈ (ordinary hf s K R).lang ↔ PrintedPositive hf s K R w := by
  refine ⟨ordinary_decodes_printed hf s K R, ?_⟩
  rintro ⟨x, y, hx, rfl, h⟩
  exact printed_positive_sentence_replay hf s K hR x y hx h

theorem ordinary_printed_accepts_iff [Fintype A] (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) {R : Nat} (hR : 1 ≤ R) (w : Word A) :
    ordinaryAccepts hf s K R w = true ↔
      PrintedPositive hf s K R w ∨ (w = 1 ∧ (1 : Word A) ∈ K) := by
  rw [ordinaryAccepts_correct, ordinary_printed_positive_iff hf s K hR]

omit [DecidableEq A] [DecidableEq S] in
private theorem printed_rank_ceiling (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) {R : Nat} {dst : Fin f} {x y : Objects A f dst}
    (h : PrintedDerives s K R x y) :
    PrintedDerives s K (K.sup FreeMonoid.length) x y := by
  induction h with
  | link E ne ht hx hz _ ih => exact .link E ne ht hx hz ih
  | decomposition p ys vs E _ ho _ ih =>
    have hCap := (candidate_budget p ys E (p.val.eval ys) id (fun _ => rfl)
      (K : Set (Word A)) (fun _ hw => Finset.le_sup (f := FreeMonoid.length) hw) ho ho).1
    exact .decomposition p ys vs E hCap ho ih

/-- The per-sample rank ceiling implements the unrestricted printed
tuple operator. If the data have no positive word the start has no
positive derivation; the epsilon bit is independent. -/
theorem ordinary_printed_uncapped_iff [Fintype A] (hf : 0 < f)
    (s : PosWord A →ₙ* S) (K : Finset (Word A)) (w : Word A) :
    ordinaryAccepts hf s K (K.sup FreeMonoid.length) w = true ↔
      (∃ R : Nat, PrintedPositive hf s K R w) ∨ (w = 1 ∧ (1 : Word A) ∈ K) := by
  rw [ordinaryAccepts_correct]
  constructor
  · rintro (h | h)
    · exact .inl ⟨_, ordinary_decodes_printed hf s K _ h⟩
    · exact .inr h
  · rintro (⟨_, x, y, hx, rfl, h⟩ | h)
    · left
      have pos : 0 < x.val.length :=
        Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr x.property)
      have hR : 1 ≤ K.sup FreeMonoid.length :=
        pos.trans_le (Finset.le_sup (f := FreeMonoid.length) hx)
      exact printed_positive_sentence_replay hf s K hR x y hx (printed_rank_ceiling s K h)
    · exact .inr h

end P13.MCFG.TupleLearning.NativeLearner
