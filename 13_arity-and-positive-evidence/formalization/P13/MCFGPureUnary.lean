import P13.MCFGTrees

/-! The equal-weight case of path contraction. A pure unary good rule
does not change fan-out and performs the ordered identity. -/
namespace P13.MCFG

variable {A : Type*} {rank d : ℕ} {arity : Fin rank → ℕ}

/-- Each child's components occur in index order in the flattened
output. Different children may interleave. -/
def Rule.Ordered (r : Rule A d arity) : Prop :=
  ∀ i : Fin rank,
    (readVars (List.ofFn r.body).flatten).filter (fun v => decide (v.1=i)) =
      List.ofFn (fun j : Fin (arity i) => (⟨i,j⟩ : Var arity))

/-- Two consecutive variables inside a row must have different
children. This says nothing about adjacency across row boundaries. -/
def Rule.NonAdjacent (r : Rule A d arity) : Prop :=
  ∀ i p q (v w : Var arity), r.body i = p ++ [Sum.inr v,Sum.inr w] ++ q → v.1≠w.1

private theorem letters_append (p q : List (Symbol A arity)) :
    letters (p++q)=letters p+letters q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons z p ih =>
    cases z <;> simp only [List.cons_append,letters,ih,Nat.add_assoc]

private theorem row_letters_le {p : List (Symbol A arity)} {ps : List (List (Symbol A arity))}
    (h : p∈ps) : letters p≤letters ps.flatten := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    rw [List.flatten_cons,letters_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have hh := ih h
      omega

private theorem read_inr {B : Type*} (vs : List (Var arity)) :
    readVars (vs.map (Sum.inr : Var arity → Sum B (Var arity))) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons,readVars,ih]

private theorem flatten_single {B : Type*} (ws : List B) : (ws.map (fun w => [w])).flatten=ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]

private theorem read_singleton_rows {e : ℕ} (r : Rule A d (fun _ : Fin 1 => e))
    (hn : r.NonAdjacent) (hz : letters (List.ofFn r.body).flatten = 0) :
    ∃ v : Fin d → Var (fun _ : Fin 1 => e), ∀ i, r.body i=[Sum.inr (v i)] := by
  have hex (i : Fin d) : ∃ v, r.body i=[Sum.inr v] := by
    have hrow : letters (r.body i)=0 :=
      Nat.le_zero.mp (hz ▸ row_letters_le (List.mem_ofFn.mpr ⟨i,rfl⟩))
    cases hb : r.body i with
    | nil => exact (r.positive i hb).elim
    | cons a as =>
      rw [hb] at hrow
      cases a with
      | inl a => simp only [letters] at hrow; omega
      | inr v =>
        cases as with
        | nil => exact ⟨v,rfl⟩
        | cons b bs =>
          cases b with
          | inl b => simp only [letters] at hrow; omega
          | inr w =>
            exact (hn i [] bs v w hb (Subsingleton.elim _ _)).elim
  choose v hv using hex
  exact ⟨v,hv⟩

private theorem singleton_rows_vars {e : ℕ} (r : Rule A d (fun _ : Fin 1 => e))
    (v : Fin d → Var (fun _ : Fin 1 => e)) (hv : ∀ i, r.body i=[Sum.inr (v i)]) :
    readVars (List.ofFn r.body).flatten=List.ofFn v := by
  have hb : r.body = (fun i => [Sum.inr (v i)]) := funext hv
  rw [hb]
  change readVars (List.ofFn ((fun w : Symbol A _ => [w]) ∘ Sum.inr ∘ v)).flatten = _
  rw [←List.map_ofFn,flatten_single,←List.map_ofFn,read_inr]

theorem pure_unary_fanout {e : ℕ} (r : Rule A d (fun _ : Fin 1 => e))
    (hn : r.NonAdjacent) (hz : letters (List.ofFn r.body).flatten = 0) : d=e := by
  obtain ⟨v,hv⟩ := read_singleton_rows r hn hz
  have hLen := r.linear.length_eq
  rw [singleton_rows_vars r v hv] at hLen
  simpa only [List.length_ofFn,enumerate,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,
    List.flatten_nil,List.append_nil] using hLen

theorem pure_unary_identity (r : Rule A d (fun _ : Fin 1 => d))
    (ho : r.Ordered) (hn : r.NonAdjacent) (hz : letters (List.ofFn r.body).flatten = 0)
    (xs : Fin 1 → Tuple A d) : r.eval xs=xs 0 := by
  obtain ⟨v,hv⟩ := read_singleton_rows r hn hz
  have hh := ho 0
  have hChild (x : Var (fun _ : Fin 1 => d)) : x.1=0 := Subsingleton.elim _ _
  simp only [hChild,decide_true,List.filter_true,singleton_rows_vars r v hv] at hh
  have he : v = fun i : Fin d => ⟨0,i⟩ := List.ofFn_injective hh
  funext i
  apply Subtype.ext
  change spell xs (r.body i)=(xs 0 i).val
  rw [hv,he]
  simp [spell,Symbol.render]

theorem pure_unary_preserves_tuple {e : ℕ} (r : Rule A d (fun _ : Fin 1 => e))
    (ho : r.Ordered) (hn : r.NonAdjacent) (hz : letters (List.ofFn r.body).flatten = 0)
    (xs : Fin 1 → Tuple A e) :
    ∃ h : d=e, ∀ i : Fin d, r.eval xs i = xs 0 (Fin.cast h i) := by
  have h := pure_unary_fanout r hn hz
  cases h
  exact ⟨rfl,congrFun (pure_unary_identity r ho hn hz xs)⟩

end P13.MCFG
