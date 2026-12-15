import P13.CappedComponentNormalize
import P13.TemplateLiteralBlocks
import P13.MCFGPureUnary
import P13.CappedNativeFactorCount

/-! Translate a literal-block decomposition of an actual native MCFG row
to the word-level fixed-cap adapter plan. -/
namespace P13.MCFG.CappedRowAlignment

open P11.FixedTyping P13.CappedComponentNormalize
variable {A : Type} {r : ℕ} {ar : Fin r → ℕ}

def before : Word A → List (Var ar × Word A) → List (Entry A (Var ar))
  | _, [] => []
  | h, (v,w) :: vs => (h.toList,v) :: before w vs

def trailing : Word A → List (Var ar × Word A) → List A
  | h, [] => h.toList
  | _, (_,w) :: vs => trailing w vs

private theorem spell_terminal (x : (i : Fin r) → Tuple A (ar i)) (w : List A) :
    spell x (w.map Sum.inl) = FreeMonoid.ofList w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [Symbol.render,ih,FreeMonoid.ofList_cons]

private theorem decode_exact (x : (i : Fin r) → Tuple A (ar i))
    (h : Word A) (vs : List (Var ar × Word A)) :
    (spell x (LiteralBlocks.decode ⟨h,vs⟩)).toList =
      source (before h vs) (fun v => (x v.1 v.2).val.toList) ++ trailing h vs := by
  induction vs generalizing h with
  | nil => simp [LiteralBlocks.decode,spell_terminal,before,trailing,source]
  | cons p vs ih =>
    obtain ⟨v,w⟩ := p
    change (spell x (h.toList.map Sum.inl ++
      Sum.inr v :: LiteralBlocks.decode ⟨w,vs⟩)).toList = _
    rw [spell_append,spell_terminal,FreeMonoid.ofList_toList,spell_cons]
    simp only [Symbol.render,FreeMonoid.toList_mul,ih,before,trailing,source,List.flatMap_cons,List.append_assoc]

theorem adapted_literal_row (x : (i : Fin r) → Tuple A (ar i)) (row : List (Symbol A ar)) :
    let p := LiteralBlocks.encode row
    adapted (fun v => (x v.1 v.2).val.toList) (trailing p.first p.following)
      (before p.first p.following) = (spell x row).toList := by
  dsimp only
  rw [adapted_exact, ← decode_exact, LiteralBlocks.decode_encode]

theorem preserves_occurrence_order (h : Word A) (vs : List (Var ar × Word A)) :
    (before h vs).map Prod.snd = vs.map Prod.fst := by
  induction vs generalizing h with
  | nil => rfl
  | cons p vs ih =>
    cases p
    simp [before,ih]


/-- The new core spells only the retained letters, before any private
adapter is applied. A literal-only output row is not made empty. -/
def core (row : List (Symbol A ar)) : List (Symbol A ar) :=
  let p := LiteralBlocks.encode row
  if p.following.isEmpty then p.first.toList.head?.toList.map Sum.inl
  else
    (before p.first p.following).flatMap
      (fun (w,v) => w.head?.toList.map Sum.inl ++ [Sum.inr v]) ++
    (trailing p.first p.following).getLast?.toList.map Sum.inl

private theorem read_append (p q : List (Symbol A ar)) :
    readVars (p ++ q) = readVars p ++ readVars q := by
  induction p with
  | nil => rfl
  | cons z p ih => cases z <;> simp [readVars,ih]

private theorem read_flatten (L : List (List (Symbol A ar))) :
    readVars L.flatten = (L.map readVars).flatten := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp [read_append,ih]

private theorem read_lits (w : List A) : readVars (w.map (Sum.inl : A → Symbol A ar)) = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem read_kept (xs : List (Entry A (Var ar))) :
    readVars (xs.flatMap (fun (w,v) => w.head?.toList.map Sum.inl ++ [Sum.inr v])) =
      xs.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,v⟩ := x
    simp [read_append,read_lits,readVars,ih]

theorem core_vars (row : List (Symbol A ar)) : readVars (core row) = readVars row := by
  dsimp only [core]
  split
  · rename_i h
    have he : (LiteralBlocks.encode row).following = [] := List.isEmpty_iff.mp h
    rw [read_lits, ← LiteralBlocks.variables_eq, he]
    rfl
  · rw [read_append,read_kept,read_lits,List.append_nil,preserves_occurrence_order,LiteralBlocks.variables_eq]

theorem core_nonempty (row : List (Symbol A ar)) (h : row ≠ []) : core row ≠ [] := by
  dsimp only [core]
  split
  · rename_i he
    have hvs : (LiteralBlocks.encode row).following = [] := List.isEmpty_iff.mp he
    have hz := LiteralBlocks.decode_encode row
    rw [LiteralBlocks.decode,hvs] at hz
    intro e
    simp only [List.map_eq_nil_iff] at e
    cases hw : (LiteralBlocks.encode row).first.toList with
    | nil => exact h (by simpa [hw] using hz.symm)
    | cons a w => simp [hw] at e
  · rename_i he
    have hvs : (LiteralBlocks.encode row).following ≠ [] :=
      fun eq => he (List.isEmpty_iff.mpr eq)
    intro e
    have hv : readVars row ≠ [] := by
      rw [←LiteralBlocks.variables_eq]
      simpa using hvs
    apply hv
    have hh := core_vars row
    simp only [core,if_neg he,e,readVars] at hh
    exact hh.symm

def coreTemplate {d : ℕ} (q : Rule A d ar) : Rule A d ar where
  body j := core (q.body j)
  positive j := core_nonempty _ (q.positive j)
  linear := by
    have ht : (fun j => readVars (core (q.body j))) = (fun j => readVars (q.body j)) :=
      funext fun j => core_vars (q.body j)
    simp only [read_flatten,List.map_ofFn,Function.comp_def,ht]
    simpa only [read_flatten,List.map_ofFn,Function.comp_def] using q.linear

theorem core_ordered {d : ℕ} (q : Rule A d ar) (h : q.Ordered) : (coreTemplate q).Ordered := by
  intro i
  have ht : (fun j => readVars (core (q.body j))) = (fun j => readVars (q.body j)) :=
    funext fun j => core_vars (q.body j)
  simpa only [coreTemplate,read_flatten,List.map_ofFn,Function.comp_def,ht] using
    (by simpa only [read_flatten,List.map_ofFn,Function.comp_def] using h i :
      ((List.ofFn (fun j => readVars (q.body j))).flatten.filter
        (fun v => decide (v.1 = i))) = List.ofFn (fun j => ⟨i,j⟩))


theorem core_singleton_blocks (row : List (Symbol A ar)) :
    P13.CappedDisplayBound.solitary ((core row).map CappedNativeFactorCount.token) := by
  have align (xs : List (Entry A (Var ar))) :
      (xs.flatMap (fun (w,v) => w.head?.toList.map (Sum.inl : A → Symbol A ar) ++ [Sum.inr v])).map
          CappedNativeFactorCount.token = heads xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨w,v⟩ := x
      cases w <;> simp [heads,CappedNativeFactorCount.token,ih]
  dsimp only [core]
  split
  · cases (LiteralBlocks.encode row).first.toList <;> trivial
  · rw [List.map_append,align]
    simpa only [List.map_map,Function.comp_def,CappedNativeFactorCount.token] using
      heads_solitary (before (LiteralBlocks.encode row).first (LiteralBlocks.encode row).following)
        (trailing (LiteralBlocks.encode row).first (LiteralBlocks.encode row).following).getLast?

end P13.MCFG.CappedRowAlignment
