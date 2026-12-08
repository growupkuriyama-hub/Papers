import P11.Contexts

namespace P11.Grammar
universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S} {N : S → Type n}

/-- A path in the rule graph, from an initial nonterminal to the
    indicated nonterminal. Both the rule and the child position are retained. -/
inductive Trace (G : Grammar h N obs) : (Sigma N) → Type (max u v w n)
  | start (X : N obs) (hi : X ∈ G.initial) : Trace G ⟨obs, X⟩
  | child (r : Rule h N) (hr : r ∈ G.rules) (j : Fin r.op.arity)
      (p : Trace G ⟨r.op.out, r.lhs⟩) : Trace G ⟨r.op.arg j, r.rhs j⟩

namespace Trace
variable {G : Grammar h N obs} {a : Sigma N}
def len : {b : Sigma N} → Trace G b → Nat
  | _, .start _ _ => 0
  | _, .child _ _ _ p => p.len + 1

/-- Listed from destination to initial. -/
def vertices : {b : Sigma N} → Trace G b → List (Sigma N)
  | _, .start X _ => [⟨obs, X⟩]
  | _, .child r _ j p => ⟨r.op.arg j, r.rhs j⟩ :: p.vertices

@[simp] theorem length_vertices (p : Trace G a) : p.vertices.length = p.len + 1 := by
  induction p with
  | start => rfl
  | child _ _ _ _ ih => simp [vertices, len, ih]

theorem truncate (p : Trace G a) {b : Sigma N} (hb : b ∈ p.vertices) :
    ∃ q : Trace G b, q.len ≤ p.len := by
  induction p with
  | start X hi =>
    simp [vertices] at hb
    subst b
    exact ⟨.start X hi, le_rfl⟩
  | child r hr j p ih =>
    simp only [vertices, List.mem_cons] at hb
    rcases hb with e | hm
    · subst b
      exact ⟨.child r hr j p, le_rfl⟩
    · obtain ⟨q, hq⟩ := ih hm
      exact ⟨q, Nat.le_trans hq (Nat.le_succ _)⟩

def Shortest (p : Trace G a) : Prop := ∀ q : Trace G a, p.len ≤ q.len

theorem exists_shortest (hp : Nonempty (Trace G a)) : ∃ p : Trace G a, p.Shortest := by
  classical
  obtain ⟨p⟩ := hp
  have hex : ∃ k : Nat, ∃ q : Trace G a, q.len = k := ⟨p.len, p, rfl⟩
  obtain ⟨q, hq⟩ := Nat.find_spec hex
  exact ⟨q, fun r => hq.symm ▸ Nat.find_min' hex ⟨r, rfl⟩⟩

theorem vertices_nodup (p : Trace G a) (hp : p.Shortest) : p.vertices.Nodup := by
  induction p with
  | start => simp [vertices]
  | child r hr j p ih =>
    simp only [vertices, List.nodup_cons]
    constructor
    · intro hx
      obtain ⟨q, hq⟩ := p.truncate hx
      have hh := hp q
      change p.len + 1 ≤ q.len at hh
      omega
    · apply ih
      intro q
      have hh := hp (.child r hr j q)
      change p.len + 1 ≤ q.len + 1 at hh
      omega

theorem length_bound [Fintype (Sigma N)] (p : Trace G a) (hp : p.Shortest) :
    p.len + 1 ≤ Fintype.card (Sigma N) := by
  classical
  rw [← p.length_vertices]
  calc
    _ = p.vertices.toFinset.card := (List.toFinset_card_of_nodup (p.vertices_nodup hp)).symm
    _ ≤ _ := Finset.card_le_univ _

theorem initial_unique {X : N obs} (hi : X ∈ G.initial)
    (p : Trace G ⟨obs, X⟩) (hp : p.Shortest) : p = .start X hi := by
  have hh := hp (.start X hi)
  cases p with
  | start => rfl
  | child => simp [len] at hh

end Trace
end P11.Grammar
