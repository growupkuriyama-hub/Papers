import P13.MCFGErasedPath

/-! The decorations split by a run can be assigned simultaneously
to all child variables, because every variable occurs exactly once
across all rows. This is the coherence step needed for interleaving. -/
namespace P13.MCFG.ErasedPath
open P11.FixedTyping

variable {A B Q : Type*} {k d : ℕ} {arity : Fin k→ℕ}

private theorem flatten_map {X Y : Type*} (f : X→Y) (rs : List (List X)) :
    rs.flatten.map f=(rs.map (List.map f)).flatten := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.flatten_cons,List.map_append,List.map_cons,ih]

private theorem vars_append (p q : List (Symbol A arity)) :
    readVars (p++q)=readVars p++readVars q := by
  induction p with
  | nil => rfl
  | cons h p ih => cases h <;> simp only [List.cons_append,readVars,ih]

private theorem vars_flatten (rs : List (List (Symbol A arity))) :
    readVars rs.flatten=(rs.map readVars).flatten := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.flatten_cons,List.map_cons,vars_append,ih]

private theorem same_by_key {X Y : Type*} {ts : List (X×Y)}
    (h : (ts.map Prod.fst).Nodup) {a b : X×Y} (ha : a∈ts) (hb : b∈ts) (he : a.1=b.1) : a=b := by
  induction ts with
  | nil => simp at ha
  | cons z ts ih =>
    have hn := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with ha|ha
    · rcases List.mem_cons.mp hb with hb|hb
      · exact ha.trans hb.symm
      · exact (hn.1 (List.mem_map.mpr ⟨b,hb,he.symm.trans (congrArg Prod.fst ha)⟩)).elim
    · rcases List.mem_cons.mp hb with hb|hb
      · exact (hn.1 (List.mem_map.mpr ⟨a,ha,he.trans (congrArg Prod.fst hb)⟩)).elim
      · exact ih hn.2 ha hb

theorem vars_erase (f : B→A) (ps : List (Symbol B arity)) :
    readVars (ps.map (erase f))=readVars ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [erase] at ih
    cases p <;> simp [erase,readVars,ih]

def buildRule (f : B→A) (r : Rule A d arity) (rows : Fin d→List (Symbol B arity))
    (hr : ∀ i, (rows i).map (erase f)=r.body i) : Rule B d arity where
  body := rows
  positive := fun i hz => r.positive i ((hr i).symm.trans (by simp [hz]))
  linear := by
    have hv := funext fun i => (vars_erase f (rows i)).symm.trans (congrArg readVars (hr i))
    rw [vars_flatten, List.map_ofFn]
    change ((List.ofFn fun i => readVars (rows i)).flatten).Perm _
    rw [hv]
    have he := r.linear
    rw [vars_flatten,List.map_ofFn] at he
    exact he

/-- Coordinated lifting of every row of one rule. The child paths
use the very substrings of the decorated parent run; no choice of
emissions is forgotten at a component boundary. -/
theorem decorated_rule (f : B→A) (E : Q→B→Q→Prop) (r : Rule A d arity)
    (xs : ∀ i,Tuple A (arity i)) (outer : Fin d→Q×Q) (z : Fin d→List B)
    (eraseZ : ∀ j, (z j).map f=(r.eval xs j).val.toList)
    (runZ : ∀ j, Path E (outer j).1 (z j) (outer j).2) :
    ∃ (s : Rule B d arity) (ys : ∀ i,Tuple B (arity i)) (jump : Var arity→Q×Q),
      (∀ j,(s.body j).map (erase f)=r.body j) ∧
      (∀ j,(s.eval ys j).val.toList=z j ∧ LocalRun E jump (outer j).1 (s.body j) (outer j).2) ∧
      ∀ v, (ys v.1 v.2).val.toList.map f=(xs v.1 v.2).val.toList ∧
        Path E (jump v).1 (ys v.1 v.2).val.toList (jump v).2 := by
  classical
  choose keys hk using fun j => trace_exists f E xs (r.body j) (z j) (runZ j) (eraseZ j)
  let pool := (List.ofFn keys).flatten
  have hKeys : pool.map Prod.fst=readVars (List.ofFn r.body).flatten := by
    have he := funext fun i => (hk i).keys
    simp only [pool,flatten_map,vars_flatten,List.map_ofFn,Function.comp_def,he]
  have hNo : (pool.map Prod.fst).Nodup := by
    rw [hKeys,r.linear.nodup_iff]
    exact enumerate_nodup _
  have pick (v : Var arity) : ∃ t∈pool,t.1=v := by
    apply List.mem_map.mp
    rw [hKeys,r.linear.mem_iff]
    exact enumerate_mem v
  choose chooseKey hPick hKey using pick
  have sel (v : Var arity) :
      (chooseKey v).2.1.map f=(xs v.1 v.2).val.toList ∧
        Path E (chooseKey v).2.2.1 (chooseKey v).2.1 (chooseKey v).2.2.2 := by
    obtain ⟨row,hr,hMem⟩ := List.mem_flatten.mp (hPick v)
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have hBoth := (hk j).child_path hMem
    have hW := congrArg (fun z : Var arity => (xs z.1 z.2).val.toList) (hKey v)
    exact ⟨hBoth.1.trans hW,hBoth.2⟩
  let jump (v : Var arity) := (chooseKey v).2.2
  let ys (i : Fin k) (j : Fin (arity i)) : PosWord B :=
    ⟨FreeMonoid.ofList (chooseKey ⟨i,j⟩).2.1,by
      intro he
      have hz := congrArg FreeMonoid.toList he
      change (chooseKey ⟨i,j⟩).2.1=[] at hz
      have hp := (sel ⟨i,j⟩).1
      rw [hz,List.map_nil] at hp
      exact (xs i j).property (FreeMonoid.toList.injective hp.symm)⟩
  have compat (j : Fin d) (t : Named B Q arity) (ht : t∈keys j) :
      (ys t.1.1 t.1.2).val.toList=t.2.1 ∧ jump t.1=t.2.2 := by
    have hP : t∈pool := List.mem_flatten.mpr ⟨keys j,List.mem_ofFn.mpr ⟨j,rfl⟩,ht⟩
    have hh := same_by_key hNo (hPick t.1) hP (hKey t.1)
    exact ⟨congrArg (fun z => z.2.1) hh,congrArg (fun z => z.2.2) hh⟩
  choose rows hRows using fun j => (hk j).rebuild ys jump (compat j)
  refine ⟨buildRule f r rows (fun j => (hRows j).1),ys,jump,
    fun j => (hRows j).1,fun j => ⟨(hRows j).2.2,(hRows j).2.1⟩,?_⟩
  intro v
  obtain ⟨i,j⟩ := v
  exact sel ⟨i,j⟩

end P13.MCFG.ErasedPath
