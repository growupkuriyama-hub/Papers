import P10.FlatTrieEquations

namespace P10.Reconstruction

structure FlatSubtrees (F : FlatForest n) (S : Signature.{0}) (label : S.Symbol → Nat) where
  value : Fin n → Term S
  labelAt : Fin n → S.Symbol
  childAt : ∀ i, Fin (S.arity (labelAt i)) → Fin n
  unfoldValue : ∀ i, value i = .node (labelAt i) (fun j => value (childAt i j))
  symbolStored : ∀ i, (F.node i).symbol = label (labelAt i)
  childrenStored : ∀ i, (F.node i).children = List.ofFn (childAt i)

private theorem words_iff_node {S : Signature.{0}} (label : S.Symbol → Nat)
    (hl : Function.Injective label) (f g : S.Symbol)
    (x : Fin (S.arity f) → Nat) (y : Fin (S.arity g) → Nat)
    (u : Fin (S.arity f) → Term S) (v : Fin (S.arity g) → Term S)
    (h : ∀ i j, x i = y j ↔ u i = v j) :
    label f :: List.ofFn x = label g :: List.ofFn y ↔ Term.node f u = Term.node g v := by
  constructor
  · intro he
    obtain ⟨h₁,h₂⟩ := List.cons.inj he
    have hfg : f=g := hl h₁
    subst g
    have hv : u=v := funext fun i => (h i i).mp (congrFun (List.ofFn_injective h₂) i)
    exact congrArg (Term.node f) hv
  · intro he
    have hfg : f=g := by injection he with h₁
    subst g
    have huv : u=v := by injection he with _ hs
    exact congrArg (List.cons (label f)) (congrArg List.ofFn
      (funext fun i => (h i i).mpr (congrFun huv i)))

theorem FlatSubtrees.keys_refine {F : FlatForest n} {S : Signature.{0}} {label : S.Symbol → Nat}
    (P : FlatSubtrees F S label) (hl : Function.Injective label)
    (ids : Vector Nat n)
    (hkeys : ∀ i j, regRead ids i = regRead ids j ↔ postKey F ids i = postKey F ids j) :
    ∀ i j, regRead ids i = regRead ids j ↔ P.value i = P.value j := by
  have general (k : Nat) : ∀ i j, (P.value i).nodes+(P.value j).nodes = k →
      (regRead ids i = regRead ids j ↔ P.value i = P.value j) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i j hsz
      rw [hkeys,postKey,postKey,P.symbolStored,P.symbolStored,P.childrenStored,P.childrenStored,
        List.map_ofFn,List.map_ofFn]
      conv_rhs => rw [P.unfoldValue i,P.unfoldValue j]
      apply words_iff_node label hl
      intro s t
      have hs : (P.value (P.childAt i s)).nodes < (P.value i).nodes := by
        rw [P.unfoldValue i]
        exact Term.nodes_child_lt (P.labelAt i) (fun j => P.value (P.childAt i j)) s
      have ht : (P.value (P.childAt j t)).nodes < (P.value j).nodes := by
        rw [P.unfoldValue j]
        exact Term.nodes_child_lt (P.labelAt j) (fun i => P.value (P.childAt j i)) t
      exact ih _ (by omega) _ _ rfl
  exact fun i j => general _ i j rfl

theorem runFixedPost_subtrees {F : FlatForest n} {S : Signature.{0}} {label : S.Symbol → Nat}
    (P : FlatSubtrees F S label) (hl : Function.Injective label)
    (w : Nat) (hw : 0 < w) (order : ∀ i j, j ∈ (F.node i).children → j < i)
    (fits : ∀ i v, v ∈ postKey F (runFixedPost F w).tables i → v < 2^w)
    (i j : Fin n) :
    regRead (runFixedPost F w).tables i = regRead (runFixedPost F w).tables j ↔ P.value i = P.value j := by
  apply P.keys_refine hl
  intro x y
  have hx := runFixedPost_equation F w order x
  have hy := runFixedPost_equation F w order y
  have hv : (runFixedPost F w).registry.Valid :=
    runInternPass_valid _ _ _ _ _ KeyInterner.initial_valid
  constructor
  · intro h
    rw [h] at hx
    exact packWords_inj hw (fits x) (fits y) (hv.2 _ _ _ hx hy)
  · intro h
    rw [h] at hx
    exact Option.some.inj (hx.symm.trans hy)

end P10.Reconstruction
