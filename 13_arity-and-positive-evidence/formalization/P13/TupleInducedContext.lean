import P13.ContextTemplates
import P13.SortedLearningLaw

/-! The context closure used by the typed sorted rule test is valid
for good tuple templates. A two-level synthetic tree frame realizes
the one-child variation, so order and gaps are not assumptions. -/
namespace P13.MCFG.TupleInduced
open P11.FixedTyping P13.Completion P13.TupleContext
open FreeMonoid

variable {A : Type*} {n d : ℕ} {arity : Fin n→ℕ}

inductive Tag (n : ℕ) where
  | root
  | middle
  | leaf (j : Fin n)

def fan (d : ℕ) (arity : Fin n→ℕ) : Tag n→ℕ
  | .root => 1
  | .middle => d
  | .leaf j => arity j

private def leafSymbols (w : Word A) : List (Symbol A (Fin.elim0 : Fin 0→ℕ)) :=
  w.toList.map Sum.inl

private theorem readVars_lit {r : ℕ} {a : Fin r→ℕ} (w : List A) :
    readVars (w.map (Sum.inl : A→Symbol A a))=[] := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem readVars_flat {r : ℕ} {a : Fin r→ℕ} (qs : List (List (Symbol A a))) :
    readVars qs.flatten=(qs.map readVars).flatten := by
  have app (p q : List (Symbol A a)) : readVars (p++q)=readVars p++readVars q := by
    induction p with
    | nil => rfl
    | cons z p ih => cases z <;> simp only [readVars,List.cons_append,ih]
  induction qs with
  | nil => rfl
  | cons p qs ih => simp only [List.flatten_cons,List.map_cons,app,ih]

def leafShape (j : Fin n) (xs : Tuple A (arity j)) : Shape A (Tag n) (fan d arity) (.leaf j) where
  rank := 0
  child := Fin.elim0
  template :=
    { body := fun k => (xs k).val.toList.map Sum.inl
      positive := fun k hk =>
        (xs k).property ((ofList_toList _).symm.trans (congrArg ofList (List.map_eq_nil_iff.mp hk)))
      linear := by
        rw [readVars_flat,List.map_ofFn]
        have he : (fun k : Fin (arity j) => readVars ((xs k).val.toList.map
            (Sum.inl : A→Symbol A (fun i : Fin 0 => fan d arity (Fin.elim0 i))))) = fun _ => [] :=
          funext (fun k => readVars_lit _)
        simp only [Function.comp_def,enumerate,List.ofFn_zero,List.flatten_nil]
        change (List.ofFn (fun k : Fin (arity j) => readVars ((xs k).val.toList.map
            (Sum.inl : A→Symbol A (fun i : Fin 0 => fan d arity (Fin.elim0 i)))))).flatten.Perm []
        rw [he]
        have hEmpty (k : ℕ) :
          (List.ofFn (fun _ : Fin k => ([] : List (Var (fun i : Fin 0 => fan d arity (Fin.elim0 i)))))).flatten=[] := by
          induction k with
          | zero => rfl
          | succ k ih => simpa only [List.ofFn_succ,List.flatten_cons,List.nil_append] using ih
        rw [hEmpty] }

def outerShape (E : TupleContext A d) (hd : 0<d) :
    Shape A (Tag n) (fan d arity) .root where
  rank := 1
  child _ := .middle
  template := ContextTemplates.contextRule E hd

def midShape (p : Rule A d arity) : Shape A (Tag n) (fan d arity) .middle where
  rank := n
  child := .leaf
  template := p

def grammar (E : TupleContext A d) (hd : 0<d) (ha : ∀ j, 0<arity j)
    (p : Rule A d arity) : Grammar A (Tag n) where
  fan := fan d arity
  fan_pos := fun | .root => Nat.zero_lt_one | .middle => hd | .leaf j => ha j
  rules := fun
    | .root => {outerShape E hd}
    | .middle => {midShape p}
    | .leaf j => {r | ∃ xs : Tuple A (arity j), r=leafShape j xs}

theorem grammar_good (E : TupleContext A d) (hd : 0<d) (ha : ∀ j, 0<arity j)
    (p : Rule A d arity) (hp : p.Ordered ∧ p.NonAdjacent) (a : A) :
    (grammar E hd ha p).Good := by
  intro i r hr
  cases i with
  | root =>
    have he : r=outerShape E hd := hr
    subst r
    exact ⟨ContextTemplates.ordered E hd,ContextTemplates.nonadjacent E a hd⟩
  | middle =>
    have he : r=midShape p := hr
    subst r
    exact hp
  | leaf j =>
    obtain ⟨xs,rfl⟩ := hr
    refine ⟨fun i => Fin.elim0 i,fun k pre q v w _ => Fin.elim0 v.1⟩

variable (E : TupleContext A d) (hd : 0<d) (ha : ∀ j, 0<arity j) (p : Rule A d arity)

def literalTree (j : Fin n) (xs : Tuple A (arity j)) : Tree (grammar E hd ha p) (.leaf j) :=
  .node (leafShape j xs) ⟨xs,rfl⟩ (fun i => Fin.elim0 i)

theorem literalTree_eval (j : Fin n) (xs : Tuple A (arity j)) :
    (literalTree E hd ha p j xs).eval=xs := by
  funext k
  apply Subtype.ext
  let vals : (i : Fin 0)→Tuple A (fan d arity (Fin.elim0 i)) :=
    fun i => (show Tree (grammar E hd ha p) (Fin.elim0 i) from Fin.elim0 i).eval
  change spell vals ((xs k).val.toList.map Sum.inl)=(xs k).val
  rw [←ofList_toList (xs k).val]
  generalize (xs k).val.toList=z
  induction z with
  | nil => rfl
  | cons a zs ih =>
    change of a * spell vals (zs.map Sum.inl)=of a*ofList zs
    rw [show spell vals (zs.map Sum.inl)=ofList zs from ih]

include hd ha in
theorem induced (hp : p.Ordered ∧ p.NonAdjacent)
    (args : (j : Fin n)→Tuple A (arity j)) (k : Fin n) :
    ∃ F : TupleContext A (arity k), ∀ x : Tuple A (arity k),
      F.fill x=E.fill (p.eval (Function.update args k x)) := by
  let G := grammar E hd ha p
  let kids (j : Fin n) : Tree G (.leaf j) := literalTree E hd ha p j (args j)
  let mid : Tree G .middle := .node (midShape p) rfl kids
  let inner : TreeFrame G .middle (.leaf k) :=
    .node (midShape p) rfl kids k (TreeFrame.hole (Tag.leaf k))
  let F : TreeFrame G .root (.leaf k) :=
    .node (outerShape E hd) rfl (fun _ => mid) (show Fin (outerShape E hd (arity:=arity)).rank from (0 : Fin 1)) inner
  let ex := args k ⟨0,ha k⟩
  have hPos : ex.val.toList≠[] := by
    intro he
    exact ex.property ((ofList_toList _).symm.trans (congrArg ofList he))
  obtain ⟨a,_,_⟩ := List.exists_cons_of_ne_nil hPos
  obtain ⟨C,hC⟩ := F.root_context (grammar_good E hd ha p hp a) rfl a
  refine ⟨C,fun x => ?_⟩
  let z : Tree G (.leaf k) := literalTree E hd ha p k x
  have hCase : Function.update (fun _ : Fin 1 => mid) 0 (inner.plug z) =
      (fun _ : Fin 1 => inner.plug z) := by
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    exact Function.update_self _ _ _
  have hKids : (fun i : Fin n => (Function.update kids k z i).eval) =
      Function.update args k x := by
    funext i
    by_cases hi : i=k
    · subst i
      simp only [Function.update_self,z,literalTree_eval]
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]
      exact literalTree_eval E hd ha p i (args i)
  have hInner : (inner.plug z).eval=p.eval (Function.update args k x) := by
    change p.eval (fun i => (Function.update kids k z i).eval)=_
    rw [hKids]
  have hh := hC z
  change C.fill z.eval=
    ((ContextTemplates.contextRule E hd).eval
      (fun i => (Function.update (fun _ : Fin 1 => mid) 0 (inner.plug z) i).eval) 0).val at hh
  rw [hCase,ContextTemplates.context_eval,hInner] at hh
  change C.fill (literalTree E hd ha p k x).eval=_ at hh
  rw [literalTree_eval] at hh
  exact hh

end P13.MCFG.TupleInduced
