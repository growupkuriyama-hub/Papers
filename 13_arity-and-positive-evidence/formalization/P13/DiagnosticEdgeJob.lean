import P13.DiagnosticSupport.TransitionConfigurationOutput

/-! Separate the structural guards of a diagnostic virtual edge
from actual transition-table access. A guard selects at most one
job: a constant, a single-letter pair test, or an alphabet scan.
The three live-to-live routes are disjoint by phase. -/
namespace P13.Diagnostics.Indexed.TransitionTape
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config

inductive EdgeJob (Q A : Type*) where
  | fixed (value : Bool)
  | letter (source target : Q×Q) (a : A)
  | scan (source target : Q×Q)

def edgeJob {n m b : ℕ} : Vertex (Fin n) (Fin m) b→Vertex (Fin n) (Fin m) b→EdgeJob (Fin n) (Fin m)
  | some none,some (some (j,s,y,g)) =>
    if s.Valid ∧ j=0 ∧ g=full b then .letter s.pair y s.a else .fixed false
  | some (some (i,t,x,_)),none =>
    .fixed (decide (i=2 ∧ x=t.diag))
  | some (some (i,t,x,f)),some (some (j,s,y,g)) =>
    if s≠t then .fixed false
    else if j=i ∧ g.val+1=f.val then .scan x y
    else if i=0 ∧ j=1 ∧ x=t.pair ∧ g=full b then .letter t.pair y t.b
    else .fixed (decide (i=1 ∧ j=2 ∧ x=t.pair ∧ y=t.pair ∧ g=full b))
  | _,_ => .fixed false

def evaluateEdgeJob {n m : ℕ} (d : Fin n→Fin m→Fin n) : EdgeJob (Fin n) (Fin m)→Bool
  | .fixed value => value
  | .letter source target a => decide (pairStep d source a=target)
  | .scan source target => seek (fun a => decide (pairStep d source a=target)) m

theorem edge_job_exact {n m b : ℕ} (d : Fin n→Fin m→Fin n)
    (p q : Vertex (Fin n) (Fin m) b) :
    evaluateEdgeJob d (edgeJob p q)=enabledIndexed d p q := by
  rcases p with _|(_|⟨i,t,x,f⟩) <;> rcases q with _|(_|⟨j,s,y,g⟩) <;>
    simp only [edgeJob,enabledIndexed,evaluateEdgeJob]
  · by_cases H : s.Valid ∧ j=0 ∧ g=full b
    · rw [if_pos H]
      change (decide (pairStep d s.pair s.a=y) : Bool)=
        decide (s.Valid ∧ j=0 ∧ y=pairStep d s.pair s.a ∧ g=full b)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun he => ⟨H.1,H.2.1,he.symm,H.2.2⟩,fun h => h.2.2.1.symm⟩
    · rw [if_neg H]
      apply Bool.eq_iff_iff.mpr
      simp only [evaluateEdgeJob,decide_eq_true_eq,Bool.false_eq_true]
      exact ⟨False.elim,fun h => H ⟨h.1,h.2.1,h.2.2.2⟩⟩
  · by_cases hs : s=t
    · subst s
      rw [if_neg (not_not_intro rfl)]
      by_cases hSame : j=i ∧ g.val+1=f.val
      · rw [if_pos hSame]
        apply Bool.eq_iff_iff.mpr
        simp only [evaluateEdgeJob,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
        refine ⟨fun hg => ⟨True.intro,Or.inl ⟨hSame,hg⟩⟩,?_⟩
        rintro ⟨_,h|h|h⟩
        · exact h.2
        · rcases h with ⟨h₀,h₁,_,_,_⟩
          have bad := hSame.1
          rw [h₀,h₁] at bad
          contradiction
        · rcases h with ⟨h₁,h₂,_,_,_⟩
          have bad := hSame.1
          rw [h₁,h₂] at bad
          contradiction
      · rw [if_neg hSame]
        by_cases hFirst : i=0 ∧ j=1 ∧ x=t.pair ∧ g=full b
        · rw [if_pos hFirst]
          apply Bool.eq_iff_iff.mpr
          simp only [evaluateEdgeJob,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
          refine ⟨fun he => ⟨True.intro,Or.inr (Or.inl ⟨hFirst.1,hFirst.2.1,hFirst.2.2.1,he.symm,hFirst.2.2.2⟩)⟩,?_⟩
          rintro ⟨_,h|h|h⟩
          · exact (hSame h.1).elim
          · exact h.2.2.2.1.symm
          · have bad := h.1
            rw [hFirst.1] at bad
            contradiction
        · rw [if_neg hFirst]
          apply Bool.eq_iff_iff.mpr
          simp only [evaluateEdgeJob,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
          refine ⟨fun h => ⟨True.intro,Or.inr (Or.inr h)⟩,?_⟩
          rintro ⟨_,h|h|h⟩
          · exact (hSame h.1).elim
          · exact (hFirst ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩).elim
          · exact h
    · rw [if_pos hs]
      simp only [evaluateEdgeJob,decide_eq_false hs,Bool.false_and]

def edgeJobDebit {n m : ℕ} : EdgeJob (Fin n) (Fin m)→ℕ
  | .fixed _ => 0
  | .letter .. => 2
  | .scan .. => 2*m

theorem edge_job_debit {n m b : ℕ} (hm : 0<m) (p q : Vertex (Fin n) (Fin m) b) :
    edgeJobDebit (edgeJob p q)≤2*m := by
  generalize edgeJob p q=j
  cases j with
  | fixed => simp [edgeJobDebit]
  | letter => dsimp [edgeJobDebit]; omega
  | scan => simp [edgeJobDebit]

theorem ordinal_edge_job_exact {n m b : ℕ} (d : Fin n→Fin m→Fin n)
    (i j : Fin (vertexWidth n m b)) :
    evaluateEdgeJob d (edgeJob (vertexCodec n m b i) (vertexCodec n m b j))=ordinalEdge d i j :=
  edge_job_exact _ _ _

end P13.Diagnostics.Indexed.TransitionTape
