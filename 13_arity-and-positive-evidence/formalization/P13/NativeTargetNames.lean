import P13.NativeTargetCasts
import P13.InternalClasses

/-! Actual target annotations use a shared short exterior for all types
at an old nonterminal. A name is chosen only for a realized type:
it is a short distribution representative, not an assumed grammar yield. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.Completion P13.TupleContext P13.Observation

variable {A S N : Type*} [Semigroup S] {f : ℕ}

def Realized (s : PosWord A →ₙ* S) (G : Grammar A N) (X : N) :=
  {θ : Fin (G.fan X) → S // ∃ t : Tree G X, type s t.eval=θ}

def realized (s : PosWord A →ₙ* S) {G : Grammar A N} {X : N} (t : Tree G X) :
    Realized s G X := ⟨type s t.eval,⟨t,rfl⟩⟩

noncomputable instance [Fintype S] (s : PosWord A →ₙ* S) (G : Grammar A N) (X : N) :
    Fintype (Realized s G X) := by
  classical
  unfold Realized
  infer_instance

theorem realized_card [Fintype S] (s : PosWord A →ₙ* S) (G : Grammar A N)
    (hF : ∀ X, G.fan X≤f) (X : N) :
    Fintype.card (Realized s G X) ≤ (Fintype.card S)^f := by
  refine (Fintype.card_le_of_injective (fun θ : Realized s G X => (θ.val : Fin (G.fan X) → S)) Subtype.val_injective).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin]
  by_cases h : Fintype.card S=0
  · simp [h,ne_of_gt (G.fan_pos X),ne_of_gt ((G.fan_pos X).trans_le (hF X))]
  · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (hF X)

theorem realized_total_card [Fintype S] [Fintype N] (s : PosWord A →ₙ* S)
    (G : Grammar A N) (hF : ∀ X, G.fan X≤f) :
    Fintype.card ((X : N) × Realized s G X) ≤ Fintype.card N*(Fintype.card S)^f := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : N, (Fintype.card S)^f :=
      Finset.sum_le_sum (fun X _ => realized_card s G hF X)
    _ = _ := by simp [Nat.mul_comm]

/-- The short exterior is independent of the type vector. This matters
when changing one child at a time in a witness for a rule. -/
structure TargetNames (s : PosWord A →ₙ* S) (G : CountedMCFG A N) (τ U : ℕ) where
  context : ∀ X, TupleContext A (G.grammar.fan X)
  name : ∀ X, Realized s G.grammar X → Tuple A (G.grammar.fan X)
  context_length : ∀ X, (context X).exteriorLength≤τ
  reaches : ∀ X (t : Tree G.grammar X), (context X).accepts G.lang t.eval
  name_length : ∀ X θ, totalLength (name X θ)≤U
  name_type : ∀ X θ, type s (name X θ)=θ.val
  name_accepted : ∀ X θ, (context X).accepts G.lang (name X θ)
  name_equiv : ∀ X (t : Tree G.grammar X), typedEquiv s G.lang t.eval (name X (realized s t))

theorem targetNames_exists [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (s : PosWord A →ₙ* S) {h : ℕ} (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s)
    (hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s) :
    ∃ c D : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ),
      Admitted s G τ f h → Nonempty (TargetNames s G τ (c*(G.g+τ+1)^D)) := by
  classical
  obtain ⟨c,D,hRep⟩ := internal_representative_of_exterior s hf hfh onto hOK
  refine ⟨c,D,?_⟩
  intro N _ G τ hAdm
  have hE X := actual_short_exterior G hAdm.2.2.2.2.1 hAdm.1 hAdm.2.2.1 X
  choose E hLen hAccept using hE
  have hFeas X (θ : Realized s G.grammar X) :
      ∃ x : Tuple A (G.grammar.fan X), type s x=θ.val ∧ (E X).accepts G.lang x := by
    obtain ⟨t,ht⟩ := θ.property
    exact ⟨t.eval,ht,hAccept X t⟩
  have hY X (θ : Realized s G.grammar X) :=
    hRep G τ hAdm (G.grammar.fan_pos X) (hAdm.2.1 X) (E X) (hLen X) θ.val (hFeas X θ)
  choose Y hType hAcc hW hEq using hY
  exact ⟨⟨E,Y,hLen,hAccept,hW,hType,hAcc,fun X t => hEq X (realized s t) t.eval rfl (hAccept X t)⟩⟩

def castContext (h : d=e) (E : TupleContext A d) : TupleContext A e := h ▸ E

theorem castContext_fill {d e : ℕ} (h : d=e) (E : TupleContext A d) (x : Tuple A d) :
    (castContext h E).fill (castTuple h x)=E.fill x := by
  subst e
  rfl

theorem castTuple_equiv {d e : ℕ} (h : d=e) (s : PosWord A →ₙ* S) {L : Set (Word A)}
    {a b : Tuple A d} (he : typedEquiv s L a b) :
    typedEquiv s L (castTuple h a) (castTuple h b) := by
  subst e
  exact he

end P13.MCFG.TupleLearning.NativeLearner
