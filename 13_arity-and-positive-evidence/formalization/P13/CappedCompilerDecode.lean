import P13.CappedCompilerTags

/-! Reverse semantics of the materialized grammar. Each private label
admits only the partial replay of its owning source rule. -/
namespace P13.MCFG.CappedPrivateLabels
open P13.Lower CappedRowAlignment CappedNativeChainTree CappedUnaryAdapter
open P13.MCFG.FanOne (RuleId)
open P13.MCFG.TupleLearning.NativeLearner (OldRule castTuple castRule_eval castTuple_cancel)
variable {A N : Type} (G : CountedMCFG A N)

def OldValue (X : N) (x : Tuple A (G.grammar.fan X)) : Prop :=
  ∃ t : Tree G.grammar X, t.eval = x

def ChildValue (q : OldRule G) (i : ChildPosition G q) (k : ℕ)
    (x : Tuple A (G.grammar.fan (q.val.2.child i))) : Prop :=
  ∃ t : Tree G.grammar (q.val.2.child i),
    replay ((childEdits q.val.2.template i).take k) t.eval = x

abbrev OldKids (q : OldRule G) := ∀ i, Tree G.grammar (q.val.2.child i)

def coreValue (q : OldRule G) (kids : OldKids G q) : Tuple A (G.grammar.fan q.val.1) :=
  (coreTemplate q.val.2.template).eval (fun i => replay (childEdits q.val.2.template i) (kids i).eval)

def HeadValue (q : OldRule G) (k : ℕ) (x : Tuple A (G.grammar.fan q.val.1)) : Prop :=
  ∃ kids : OldKids G q, replay ((headEdits q.val.2.template).take k) (coreValue G q kids) = x

def Meaning : (X : Label G) → Tuple A (fan G X) → Prop
  | .inl X, x => OldValue G X x
  | .inr (.inl ⟨q,i,k⟩), x => ChildValue G q i (k+1) x
  | .inr (.inr ⟨q,k⟩), x => HeadValue G q k x

private theorem transport_meaning {X Y : Label G} (e : X = Y) {d : ℕ}
    (hx : fan G X = d) (hy : fan G Y = d) (x : Tuple A (fan G X)) :
    Meaning G X x ↔ Meaning G Y (castTuple hy.symm (castTuple hx x)) := by
  subst Y
  rw [castTuple_cancel]

private theorem child_meaning (q : OldRule G) (i : ChildPosition G q)
    (k : ℕ) (hk : k ≤ (childEdits q.val.2.template i).length)
    (x : Tuple A (fan G (childAt G q i k hk))) :
    Meaning G (childAt G q i k hk) x ↔
      ChildValue G q i k (castTuple (childAt_fan G q i k hk) x) := by
  cases k with
  | zero => simp [childAt,Meaning,old,OldValue,ChildValue,replay,castTuple]
  | succ k =>
    have hLabel : childAt G q i (k+1) hk =
        .inr (.inl ⟨q,i,⟨k, Nat.lt_of_succ_le hk⟩⟩) := by
      simp [childAt,Nat.succ_ne_zero]
    exact transport_meaning G hLabel (childAt_fan G q i (k+1) hk) rfl x

private theorem head_meaning (q : OldRule G) (k : ℕ)
    (hk : k ≤ (headEdits q.val.2.template).length)
    (x : Tuple A (fan G (headAt G q k hk))) :
    HeadValue G q k (castTuple (headAt_fan G q k hk) x) →
      Meaning G (headAt G q k hk) x := by
  by_cases he : k = (headEdits q.val.2.template).length
  · have hLabel : headAt G q k hk = old G q.val.1 := by simp [headAt,he]
    rintro ⟨kids,h⟩
    apply (transport_meaning G hLabel (headAt_fan G q k hk) rfl x).mpr
    refine ⟨.node q.val.2 ((G.exactRules _).mp q.property) kids,?_⟩
    change q.val.2.template.eval (fun i => (kids i).eval) = castTuple (headAt_fan G q k hk) x
    rw [←finite_rule_replay]
    simpa [he,coreValue] using h
  · have hLabel : headAt G q k hk =
        .inr (.inr ⟨q,⟨k, Nat.lt_of_le_of_ne hk he⟩⟩) := by simp [headAt,he]
    exact (transport_meaning G hLabel (headAt_fan G q k hk) rfl x).mpr

private theorem head_meaning_before (q : OldRule G) (k : HeadStage G q)
    (x : Tuple A (fan G (headAt G q k (Nat.le_of_lt k.isLt)))) :
    Meaning G (headAt G q k (Nat.le_of_lt k.isLt)) x →
      HeadValue G q k (castTuple (headAt_fan G q k (Nat.le_of_lt k.isLt)) x) := by
  have hLabel : headAt G q k (Nat.le_of_lt k.isLt) = .inr (.inr ⟨q,k⟩) := by
    simp [headAt,Nat.ne_of_lt k.isLt]
  exact (transport_meaning G hLabel (headAt_fan G q k (Nat.le_of_lt k.isLt)) rfl x).mp

private theorem take_step {E : Type} (es : List E) (k : Fin es.length) :
    es.take (k+1) = es.take k ++ [es.get k] := by
  induction es with
  | nil => exact Fin.elim0 k
  | cons a es ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · exact congrArg (a::·) (ih j)

private theorem shape_step_eval {d : ℕ} (X Y : DLabel (skeleton G) (d:=d))
    (e : Edit A d) (ys : (i : Fin 1) → Tuple A (fan G X.val)) :
    castTuple Y.property ((stepShape (skeleton G) X Y e).template.eval ys) =
      (rule e).eval (fun i => castTuple X.property (ys i)) := by
  have hh := castRule_eval Y.property.symm (funext fun _ : Fin 1 => X.property.symm)
    (rule e) (fun i => castTuple X.property (ys i))
  have hhArgs : (fun i : Fin 1 => castTuple (congrFun (funext fun _ : Fin 1 => X.property.symm) i)
    (castTuple X.property (ys i))) = ys := funext fun i => castTuple_cancel X.property (ys i)
  rw [hhArgs] at hh
  change castTuple Y.property ((P13.MCFG.TupleLearning.NativeLearner.castRule Y.property.symm
    (funext fun _ : Fin 1 => X.property.symm) (rule e)).eval ys) = _
  rw [hh,castTuple_cancel]

def StepOk (p : RuleId (skeleton G)) : Prop :=
  ∀ xs : (i : Fin p.2.rank) → Tuple A (fan G (p.2.child i)),
    (∀ i, Meaning G (p.2.child i) (xs i)) →
    Meaning G p.1 (p.2.template.eval xs)

private theorem child_step_ok (q : OldRule G) (i : ChildPosition G q) (k : ChildStage G q i) :
    StepOk G (tagged G (.inr (.inl ⟨q,i,k⟩))) := by
  intro xs hs
  let X := childD G q i k (Nat.le_of_lt k.isLt)
  let Y := childD G q i (k+1) (Nat.succ_le_of_lt k.isLt)
  let es := childEdits q.val.2.template i
  change Meaning G Y.val ((stepShape (skeleton G) X Y (es.get k)).template.eval xs)
  apply (child_meaning G q i (k+1) (Nat.succ_le_of_lt k.isLt) _).mpr
  change ChildValue G q i (k+1) (castTuple Y.property
    ((stepShape (skeleton G) X Y (es.get k)).template.eval xs))
  rw [shape_step_eval]
  obtain ⟨t,ht⟩ := (child_meaning G q i k (Nat.le_of_lt k.isLt) _).mp (hs (0 : Fin 1))
  refine ⟨t,?_⟩
  change replay (es.take (k+1)) t.eval = _
  rw [take_step es k,replay_append,ht]
  change (rule (es.get k)).eval (fun _ => castTuple X.property (xs (0 : Fin 1))) = _
  apply congrArg (rule (es.get k)).eval
  funext j
  rw [show j = 0 from Subsingleton.elim ..]

private theorem head_step_ok (q : OldRule G) (k : HeadStage G q) :
    StepOk G (tagged G (.inr (.inr ⟨q,k⟩))) := by
  intro xs hs
  let X := headD G q k (Nat.le_of_lt k.isLt)
  let Y := headD G q (k+1) (Nat.succ_le_of_lt k.isLt)
  let es := headEdits q.val.2.template
  change Meaning G Y.val ((stepShape (skeleton G) X Y (es.get k)).template.eval xs)
  apply head_meaning G q (k+1) (Nat.succ_le_of_lt k.isLt)
  change HeadValue G q (k+1) (castTuple Y.property
    ((stepShape (skeleton G) X Y (es.get k)).template.eval xs))
  rw [shape_step_eval]
  obtain ⟨kids,hk⟩ := head_meaning_before G q k _ (hs (0 : Fin 1))
  refine ⟨kids,?_⟩
  change replay (es.take (k+1)) (coreValue G q kids) = _
  rw [take_step es k,replay_append,hk]
  change (rule (es.get k)).eval (fun _ => castTuple X.property (xs (0 : Fin 1))) = _
  apply congrArg (rule (es.get k)).eval
  funext j
  rw [show j = 0 from Subsingleton.elim ..]

private theorem core_step_ok (q : OldRule G) : StepOk G (tagged G (.inl q)) := by
  classical
  intro xs hs
  let X := headD G q 0 (Nat.zero_le _)
  let Y := finalChild G q
  let C := coreTemplate q.val.2.template
  let a := funext fun i => (Y i).property.symm
  change Meaning G X.val ((P13.MCFG.TupleLearning.NativeLearner.castRule X.property.symm a C).eval xs)
  apply head_meaning G q 0 (Nat.zero_le _)
  have hs' (i : Fin q.val.2.rank) : ChildValue G q i (childEdits q.val.2.template i).length
      (castTuple (Y i).property (xs i)) :=
    (child_meaning G q i _ le_rfl _).mp (hs i)
  choose kids hk using hs'
  refine ⟨kids,?_⟩
  change coreValue G q kids = castTuple X.property
    ((P13.MCFG.TupleLearning.NativeLearner.castRule X.property.symm a C).eval xs)
  have hr (i) : replay (childEdits q.val.2.template i) (kids i).eval =
      castTuple (Y i).property (xs i) := by simpa using hk i
  have hh := castRule_eval X.property.symm a C (fun i => castTuple (Y i).property (xs i))
  have hhArgs : (fun i => castTuple (congrFun a i) (castTuple (Y i).property (xs i))) = xs :=
    funext fun i => castTuple_cancel (Y i).property (xs i)
  rw [hhArgs] at hh
  rw [hh,castTuple_cancel]
  exact congrArg C.eval (funext hr)

theorem tagged_step_ok (t : Tag G) : StepOk G (tagged G t) := by
  rcases t with q | (⟨q,i,k⟩ | ⟨q,k⟩)
  · exact core_step_ok G q
  · exact child_step_ok G q i k
  · exact head_step_ok G q k

theorem compiled_meaning {X : Label G} (t : Tree (compiled G) X) :
    Meaning G X t.eval := by
  induction t with
  | node p hp kids ih =>
    obtain ⟨tag,he⟩ := hp
    have h : StepOk G ⟨_,p⟩ := he ▸ tagged_step_ok G tag
    exact h (fun i => (kids i).eval) ih

theorem compiled_backward {X : N} (u : Tree (compiled G) (old G X)) :
    ∃ t : Tree G.grammar X, t.eval = u.eval := compiled_meaning G u

theorem compiled_language_eq [Fintype N] : (counted G).lang = G.lang := by
  ext w
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨t,ht⟩ := compiled_backward G u
    exact ⟨t,by simpa [ht] using hu⟩
  · rintro ⟨t,ht⟩
    obtain ⟨u,hu⟩ := compiled_forward G t
    exact ⟨u,by simpa [hu] using ht⟩

end P13.MCFG.CappedPrivateLabels
