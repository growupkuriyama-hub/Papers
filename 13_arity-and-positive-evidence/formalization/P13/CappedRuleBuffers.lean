import P13.CappedRowBuffers

/-! Assemble all row plans of one linear nondeleting rule. The native
linearity certificate rules out two conflicting edits to the same child
component, even when successive components occur in different rows. -/
namespace P13.MCFG.CappedRowAlignment

open P11.FixedTyping
variable {A : Type} {r d : ℕ} {ar : Fin r → ℕ}

def rowBuffers (q : Rule A d ar) (j : Fin d) : List (Buffer A ar) :=
  let p := LiteralBlocks.encode (q.body j)
  buffers p.first p.following

def ruleBuffers (q : Rule A d ar) : List (Buffer A ar) :=
  (List.ofFn (rowBuffers q)).flatten

private theorem read_app (v w : List (Symbol A ar)) :
    readVars (v ++ w) = readVars v ++ readVars w := by
  induction v with
  | nil => rfl
  | cons s v ih => cases s <;> simp [readVars,ih]

private theorem read_flat (rows : List (List (Symbol A ar))) :
    readVars rows.flatten = (rows.map readVars).flatten := by
  induction rows with
  | nil => rfl
  | cons x xs ih => simp [read_app,ih]

theorem buffer_permutation (q : Rule A d ar) :
    ((ruleBuffers q).map Prod.fst).Perm (enumerate ar) := by
  have h : (fun j => (rowBuffers q j).map Prod.fst) = fun j => readVars (q.body j) := by
    funext j
    rw [rowBuffers,buffer_slots,LiteralBlocks.variables_eq]
  simpa only [ruleBuffers,List.map_flatten,List.map_ofFn,Function.comp_def,h] using
    (by simpa only [read_flat,List.map_ofFn,Function.comp_def] using q.linear :
      (List.ofFn fun j => readVars (q.body j)).flatten.Perm (enumerate ar))

theorem buffer_no_conflict (q : Rule A d ar) : ((ruleBuffers q).map Prod.fst).Nodup :=
  (buffer_permutation q).nodup_iff.mpr (enumerate_nodup _)

def lookup (v : Var ar) : List (Buffer A ar) → List A × List A
  | [] => ([],[])
  | (w,p,s) :: rest => if v = w then (p,s) else lookup v rest

private theorem lookup_hit (xs : List (Buffer A ar)) (hn : (xs.map Prod.fst).Nodup)
    (p : Buffer A ar) (hp : p ∈ xs) : lookup p.1 xs = p.2 := by
  induction xs with
  | nil => simp at hp
  | cons b xs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨v,u,w⟩ := b
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [lookup]
    · have hv : p.1 ≠ v := fun he => hb (he ▸ List.mem_map.mpr ⟨p,hp,rfl⟩)
      simp [lookup,hv,ih ht hp]

def decorated (q : Rule A d ar) (x : (i : Fin r) → Tuple A (ar i)) :
    (i : Fin r) → Tuple A (ar i) := fun i j =>
  let w := lookup ⟨i,j⟩ (ruleBuffers q)
  ⟨FreeMonoid.ofList w.1 * (x i j).val * FreeMonoid.ofList w.2, by
    intro h
    have hh := congrArg FreeMonoid.length h
    simp only [FreeMonoid.length_mul, FreeMonoid.length_one] at hh
    exact (x i j).property (FreeMonoid.length_eq_zero.mp (by omega))⟩

def headSuffix (q : Rule A d ar) (j : Fin d) : List A :=
  let p := LiteralBlocks.encode (q.body j)
  if p.following.isEmpty then p.first.toList.drop 1 else []

/-- One shared child assignment realizes all row plans simultaneously. -/
theorem core_rule_semantics (q : Rule A d ar) (x : (i : Fin r) → Tuple A (ar i))
    (j : Fin d) :
    ((coreTemplate q).eval (decorated q x) j).val.toList ++ headSuffix q j =
      (q.eval x j).val.toList := by
  change (spell (decorated q x) (core (q.body j))).toList ++ headSuffix q j =
    (spell x (q.body j)).toList
  apply core_with_child_buffers
  intro p hp
  have hr : p ∈ ruleBuffers q :=
    List.mem_flatten.mpr ⟨rowBuffers q j,List.mem_ofFn.mpr ⟨j,rfl⟩,hp⟩
  have hh := lookup_hit _ (buffer_no_conflict q) p hr
  simp [decorated,hh,FreeMonoid.toList_mul]

end P13.MCFG.CappedRowAlignment
