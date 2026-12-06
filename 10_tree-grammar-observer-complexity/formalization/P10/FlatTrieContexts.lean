import P10.FlatTrieSubtrees

namespace P10.Reconstruction

inductive ContextOrigin (S : Signature.{0}) (n : Nat) where
  | root
  | branch (parent : Fin n) (symbol : S.Symbol) (hole : Fin (S.arity symbol))
      (side : (j : Fin (S.arity symbol)) → j ≠ hole → Term S)

def ContextOrigin.denote {S : Signature.{0}} {n : Nat} (ctx : Fin n → Context S) :
    ContextOrigin S n → Context S
  | .root => .hole
  | .branch p f j side => (ctx p).compose (.step f j side .hole)

def ContextOrigin.words {S : Signature.{0}} {n : Nat} (label : S.Symbol → Nat)
    (treeId : Term S → Nat) (ctxId : Fin n → Nat) : ContextOrigin S n → List Nat
  | .root => []
  | .branch p f j side => contextWords label treeId (ctxId p) f j side

structure FlatContexts (F : FlatForest n) (S : Signature.{0}) (label : S.Symbol → Nat)
    (treeId : Term S → Nat) (treeIds : Vector Nat n) where
  value : Fin n → Context S
  origin : Fin n → ContextOrigin S n
  hasValue : ∀ i, value i = (origin i).denote value
  parentBefore : ∀ i p f j side, origin i = .branch p f j side → i < p
  parentStored : ∀ i p slot, (F.node i).parent = some (p,slot) → i < p
  wordsStored : ∀ ctxIds i,
    preKey F treeIds ctxIds i = (origin i).words label treeId (regRead ctxIds)

private theorem ctx_extension_not_hole {S : Signature.{0}} (c : Context S) (f : S.Symbol)
    (j : Fin (S.arity f)) (side : (i : Fin (S.arity f)) → i ≠ j → Term S) :
    c.compose (.step f j side .hole) ≠ .hole := by
  cases c <;> simp [Context.compose]

theorem FlatContexts.keys_refine {F : FlatForest n} {S : Signature.{0}} {label : S.Symbol → Nat}
    {treeId : Term S → Nat} {treeIds : Vector Nat n} (P : FlatContexts F S label treeId treeIds)
    (hl : Function.Injective label) (hi : Function.Injective treeId) (ctxIds : Vector Nat n)
    (hkeys : ∀ i j, regRead ctxIds i = regRead ctxIds j ↔ preKey F treeIds ctxIds i = preKey F treeIds ctxIds j) :
    ∀ i j, regRead ctxIds i = regRead ctxIds j ↔ P.value i = P.value j := by
  have general (k : Nat) : ∀ i j, (n-i.val)+(n-j.val)=k →
      (regRead ctxIds i = regRead ctxIds j ↔ P.value i = P.value j) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i j hsz
      rw [hkeys,P.wordsStored,P.wordsStored]
      conv_rhs => rw [P.hasValue i,P.hasValue j]
      cases h₁ : P.origin i with
      | root =>
        cases h₂ : P.origin j with
        | root => simp [ContextOrigin.words,ContextOrigin.denote]
        | branch p g v y =>
          simp [ContextOrigin.words,ContextOrigin.denote,contextWords,
            Ne.symm (ctx_extension_not_hole (P.value p) g v y)]
      | branch p f u x =>
        cases h₂ : P.origin j with
        | root =>
          simp [ContextOrigin.words,ContextOrigin.denote,contextWords,
            ctx_extension_not_hole (P.value p) f u x]
        | branch q g v y =>
          have hpi : i < p := P.parentBefore i p f u x h₁
          have hqj : j < q := P.parentBefore j q g v y h₂
          have hm : (n-p.val)+(n-q.val) < k := by
            have hp' := p.isLt
            have hq' := q.isLt
            change i.val < p.val at hpi
            change j.val < q.val at hqj
            omega
          simp only [ContextOrigin.words,ContextOrigin.denote]
          rw [contextWords_eq_key hl,extend_eq_iff_parent_and_frame hi,Prod.mk.injEq]
          rw [ih _ hm p q rfl]
  exact fun i j => general _ i j rfl

theorem runFixedPre_contexts {F : FlatForest n} {S : Signature.{0}} {label : S.Symbol → Nat}
    {treeId : Term S → Nat} {treeIds : Vector Nat n} (P : FlatContexts F S label treeId treeIds)
    (hl : Function.Injective label) (hi : Function.Injective treeId) (w : Nat) (hw : 0 < w)
    (fits : ∀ i v, v ∈ preKey F treeIds (runFixedPre F treeIds w).tables i → v < 2^w)
    (i j : Fin n) :
    regRead (runFixedPre F treeIds w).tables i = regRead (runFixedPre F treeIds w).tables j ↔
      P.value i = P.value j := by
  apply P.keys_refine hl hi
  intro x y
  have hx := runFixedPre_equation F treeIds w P.parentStored x
  have hy := runFixedPre_equation F treeIds w P.parentStored y
  have hv : (runFixedPre F treeIds w).registry.Valid :=
    runInternPass_valid _ _ _ _ _ KeyInterner.initial_valid
  constructor
  · intro h
    rw [h] at hx
    exact packWords_inj hw (fits x) (fits y) (hv.2 _ _ _ hx hy)
  · intro h
    rw [h] at hx
    exact Option.some.inj (hx.symm.trans hy)

end P10.Reconstruction
