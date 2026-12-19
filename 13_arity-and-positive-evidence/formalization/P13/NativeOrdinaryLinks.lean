import P13.CappedUnaryAdapter
import P13.NativeRuleReplay

/-! A printed shared-context link is an actual identity rule in the native
ordinary tuple learner, not a claim that the observed links are transitive. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.TupleContext P13.MCFG.TupleLearning.Candidates
open P13.MCFG.CappedUnaryAdapter

variable {A : Type*}

private def identity (d : ℕ) : Rule A d (arity d) where
  body j := [Sum.inr (slot j)]
  positive _ := by simp
  linear := by
    have hl : (List.ofFn fun j : Fin d => [(Sum.inr (slot j) : Symbol A (arity d))]).flatten =
        List.ofFn fun j : Fin d => (Sum.inr (slot j) : Symbol A (arity d)) := by
      change (List.ofFn ((fun a => [a]) ∘ fun j : Fin d => (Sum.inr (slot j) : Symbol A (arity d)))).flatten = _
      rw [←List.map_ofFn]
      generalize (List.ofFn fun j : Fin d => (Sum.inr (slot j) : Symbol A (arity d))) = xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hl]
    have hr : readVars (List.ofFn fun j : Fin d => (Sum.inr (slot j) : Symbol A (arity d))) =
        List.ofFn (slot (d:=d)) := by
      change readVars (List.ofFn (Sum.inr ∘ slot)) = _
      rw [←List.map_ofFn]
      generalize (List.ofFn (slot (d:=d))) = xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [readVars,ih]
    rw [hr]
    simpa only [enumerate,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
      List.append_nil] using (List.Perm.refl (List.ofFn (slot (d:=d))))

private theorem identity_eval {d : ℕ} (x : Tuple A d) :
    (identity d).eval (fun _ => x) = x := by
  funext j
  apply Subtype.ext
  change spell (fun _ => x) [Sum.inr (slot j)] = _
  simp [spell,Symbol.render,slot]

private theorem identity_ordered (d : Nat) : (identity (A := A) d).Ordered := by
  intro i
  have hi : i = 0 := Subsingleton.elim ..
  subst i
  change (readVars (List.ofFn fun j : Fin d =>
    [(Sum.inr (slot j) : Symbol A (arity d))]).flatten).filter _ = _
  have hv (x : Var (arity d)) : x.1 = 0 := Subsingleton.elim ..
  have hp : (fun v : Var (arity d) => decide (v.1 = 0)) = fun _ => true := by
    funext z
    simp [hv z]
  rw [hp, List.filter_true]
  change readVars (List.ofFn ((fun w => [w]) ∘
    fun j : Fin d => (Sum.inr (slot j) : Symbol A (arity d)))).flatten = _
  rw [← List.map_ofFn]
  suffices ∀ xs : List (Var (arity d)),
      readVars (((xs.map Sum.inr : List (Symbol A (arity d))).map
      (fun w => [w])).flatten) = xs by
    change readVars ((List.ofFn (Sum.inr ∘ (slot (d := d)))).map
      (fun w => [w])).flatten = List.ofFn (slot (d := d))
    rw [← List.map_ofFn]
    exact this _
  intro xs
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons, List.singleton_append, readVars, ih]

private theorem identity_nonAdjacent (d : Nat) :
    (identity (A := A) d).NonAdjacent := by
  intro i p q v w h
  exfalso
  have impossible := congrArg List.length h
  change 1 = (p ++ [Sum.inr v, Sum.inr w] ++ q).length at impossible
  simp at impossible
  omega

private def identityOperation {f : Nat} (dst : Fin f) :
    Operation A 1 (fun _ => dst) dst :=
  ⟨identity (dst.val + 1), identity_ordered _, identity_nonAdjacent _⟩

variable {S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] [Fintype A]
variable {f : Nat}
local instance nativeOrdinaryLinksWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

/-- Any literal test of the printed form is replayable in the ordinary
hypothesis, with no assumption that the sample lies in a promise language. -/
theorem replay_ordinary_display (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) {R r : Nat} (hR : r ≤ R)
    {src : Fin r → Fin f} {dst : Fin f} (p : Operation A r src dst)
    (x : Objects A f dst) (ys : ∀ j, Objects A f (src j))
    (E : TupleContext A (dst.val + 1))
    (hType : type s x = type s (p.val.eval ys))
    (hx : E.fill x ∈ K) (hz : E.fill (p.val.eval ys) ∈ K)
    (hX : ∀ i, (x i).val ∈ pool K) (hY : ∀ j i, (ys j i).val ∈ pool K)
    (kids : ∀ j, Tree (ordinary hf s K R).grammar (named (pool K) (src j) (ys j) (hY j))) :
    ∃ t : Tree (ordinary hf s K R).grammar (named (pool K) dst x hX),
      t.eval = p.val.eval (fun j => (kids j).eval) := by
  obtain ⟨hRow, hTest⟩ := ordinary_pass_enumerated s p E x ys hType hx hz
  exact replay_test (pool K) s id K hf (ordinarySource K) R hR
    p hRow x ys hTest hX hY kids

theorem replay_observed_link (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) {R : Nat} (hR : 1 ≤ R)
    {dst : Fin f} (x z : Objects A f dst)
    (E : TupleContext A (dst.val + 1))
    (hType : type s x = type s z) (hx : E.fill x ∈ K) (hz : E.fill z ∈ K)
    (hX : ∀ i, (x i).val ∈ pool K) (hZ : ∀ i, (z i).val ∈ pool K)
    (t : Tree (ordinary hf s K R).grammar (named (pool K) dst z hZ)) :
    ∃ t' : Tree (ordinary hf s K R).grammar (named (pool K) dst x hX),
      t'.eval = t.eval := by
  let p : Operation A 1 (fun _ => dst) dst := identityOperation dst
  have hi (y : Objects A f dst) : p.val.eval (fun _ => y) = y := identity_eval y
  have hType' : type s x = type s (p.val.eval (fun _ => z)) := by rw [hi]; exact hType
  have hz' : E.fill (p.val.eval (fun _ => z)) ∈ K := by rw [hi]; exact hz
  obtain ⟨t', he⟩ := replay_ordinary_display hf s K hR p x (fun _ => z) E
    hType' hx hz' hX (fun _ => hZ) (fun _ => t)
  exact ⟨t', he.trans (hi t.eval)⟩

/-- Positive derivation at an observed name in the printed presentation
with explicit links and exact decompositions; the start is handled
separately. Links are only between distinct observed names. -/
inductive PrintedDerives (s : PosWord A →ₙ* S) (K : Finset (Word A)) (R : Nat) :
    {dst : Fin f} → Objects A f dst → Objects A f dst → Prop
  | link {dst : Fin f} {x z out : Objects A f dst}
      (E : TupleContext A (dst.val + 1)) :
      x ≠ z → type s x = type s z → E.fill x ∈ K → E.fill z ∈ K →
      PrintedDerives s K R z out → PrintedDerives s K R x out
  | decomposition {r : Nat} {src : Fin r → Fin f} {dst : Fin f}
      (p : Operation A r src dst) (ys vs : ∀ j, Objects A f (src j))
      (E : TupleContext A (dst.val + 1)) :
      r ≤ R → E.fill (p.val.eval ys) ∈ K →
      (∀ j, PrintedDerives s K R (ys j) (vs j)) →
      PrintedDerives s K R (p.val.eval ys) (p.val.eval vs)

omit [Fintype A] in
private theorem observed_in_pool (K : Finset (Word A))
    {dst : Fin f} (z : Objects A f dst) (E : TupleContext A (dst.val + 1))
    (h : E.fill z ∈ K) : ∀ i, (z i).val ∈ pool K :=
  fun i => pool_exact.mpr ⟨_, h, component_factor E z i⟩

set_option maxHeartbeats 800000 in
theorem printed_replay_native (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) {R : Nat} (hR : 1 ≤ R) {dst : Fin f}
    {x v : Objects A f dst} (d : PrintedDerives s K R x v) :
    ∃ hx : ∀ i, (x i).val ∈ pool K,
      ∃ t : Tree (ordinary hf s K R).grammar (named (pool K) dst x hx), t.eval = v := by
  induction d with
  | @link dst x z out E _ ht hx hz _ ih =>
    obtain ⟨hZ, t, he⟩ := ih
    let hX := observed_in_pool K x E hx
    obtain ⟨u, hu⟩ := replay_observed_link hf s K hR x z E ht hx hz hX hZ t
    exact ⟨hX, u, hu.trans he⟩
  | decomposition p ys vs E cap hObs _ ih =>
    choose hY trees he using ih
    let hX := observed_in_pool K (p.val.eval ys) E hObs
    obtain ⟨u, hu⟩ := replay_ordinary_display hf s K cap p (p.val.eval ys) ys E
      rfl hObs hObs hX hY trees
    exact ⟨hX, u, hu.trans (congrArg p.val.eval (funext he))⟩

/-- The explicit start rule for a positive datum is replayed by the
native fresh start, with exactly the same positive output. -/
theorem printed_positive_sentence_replay (hf : 0 < f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) {R : Nat} (hR : 1 ≤ R)
    (w v : PosWord A) (hw : w.val ∈ K)
    (d : PrintedDerives s K R (dst := root hf) (fun _ => w) (fun _ => v)) :
    v.val ∈ (ordinary hf s K R).lang := by
  obtain ⟨hx, t, he⟩ := printed_replay_native hf s K hR d
  have h := replay_start (pool K) s id K hf (ordinarySource K) R
    (fun _ => w) hx hw t
  change (t.eval (0 : Fin 1)).val ∈ (ordinary hf s K R).lang at h
  rw [he] at h
  exact h

end P13.MCFG.TupleLearning.NativeLearner
