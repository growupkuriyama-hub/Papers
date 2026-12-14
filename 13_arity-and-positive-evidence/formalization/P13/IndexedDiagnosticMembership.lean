import P13.IndexedDiagnosticReduction

/-! The positive finite-transformation test also has an explicit
inductive-counting controller. Its read-only edge operation is the
existing ordinal emitter; no graph matrix is stored by the controller. -/
namespace P13.Diagnostics.Indexed

open P11.FixedTyping.LabelledGraph Relation
open P11.FixedTyping.LabelledGraph.Stream.Machine
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.IndexedMachine

def adjacencyStep {v : ℕ} (e : Fin v→Fin v→Bool) (p a : Fin v) : Fin v :=
  if e p a then a else p

def stutteringEdge {v : ℕ} (e : Fin v→Fin v→Bool) (p z : Fin v) : Bool :=
  e p z || decide (p=z)

theorem stutteringEdge_exact {v : ℕ} (e : Fin v→Fin v→Bool) (p z : Fin v) :
    stutteringEdge e p z=true ↔ HasArc (adjacencyStep e) p z := by
  unfold stutteringEdge HasArc
  rw [Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (h|rfl)
    · exact ⟨z,by simp [adjacencyStep,h]⟩
    · exact ⟨p,by simp [adjacencyStep]⟩
  · rintro ⟨a,h⟩
    unfold adjacencyStep at h
    split at h
    · rename_i he
      subst z
      exact .inl he
    · exact .inr h

theorem adjacency_reach {v : ℕ} (e : Fin v→Fin v→Bool) (p z : Fin v) :
    Reach (adjacencyStep e) p z ↔ ReflTransGen (fun i j => e i j=true) p z := by
  rw [reach_iff_arcPath]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      rcases (stutteringEdge_exact e _ _).mpr h |> (Iff.of_eq (Bool.or_eq_true _ _)).mp with h|h
      · exact .tail ih h
      · exact (of_decide_eq_true h) ▸ ih
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      exact .tail ih ((stutteringEdge_exact e _ _).mp ((Iff.of_eq (Bool.or_eq_true _ _)).mpr (.inl h)))

def dagMembership {n m : ℕ} (d : Fin n→Fin m→Fin n) :
    let v := vertexWidth n m (n^2-1)
    Code (Layout v (Fin v)) (Choice (Fin v)) Unit :=
  let b := n^2-1
  let v := vertexWidth n m b
  let s := firstIndex n m b
  let z := lastIndex n m b
  layoutCode (adjacencyStep (ordinalEdge d)) (ordinalVertex s) s z (v-1) v
    (stutteringEdge (ordinalEdge d)) (Nat.sub_le v 1)

def dagMembershipStart (n m : ℕ) :
    let v := vertexWidth n m (n^2-1)
    Layout v (Fin v) :=
  let b := n^2-1
  let v := vertexWidth n m b
  let s := firstIndex n m b
  packControl v (start v (v-1) (Nat.zero_lt_of_lt s.isLt) (Nat.sub_le v 1))

theorem dagMembership_exact {n m : ℕ} (d : Fin n→Fin m→Fin n) (hn : 0<n) (hm : 0<m) :
    Run (dagMembership d) (dagMembershipStart n m) () ↔ TableCondition d := by
  unfold dagMembership dagMembershipStart
  dsimp only
  rw [layout_ordinal_run_iff _ _ _ _ (stutteringEdge_exact (ordinalEdge d))]
  exact (not_congr (adjacency_reach _ _ _)).trans (table_to_dag d hn hm).2.symm

theorem dagMembership_short {n m : ℕ} (d : Fin n→Fin m→Fin n) (hn : 0<n) (hm : 0<m) :
    let v := vertexWidth n m (n^2-1)
    TableCondition d ↔ ∃ tr,tr.length≤v^4+2*v^3+3*v^2+4*v+2 ∧
      replay (dagMembership d) tr (dagMembershipStart n m)=some () := by
  dsimp only
  let b := n^2-1
  let v := vertexWidth n m b
  let s := firstIndex n m b
  let z := lastIndex n m b
  have he : TableCondition d ↔ ¬ Reach (adjacencyStep (ordinalEdge d)) s z :=
    (table_to_dag d hn hm).2.trans (not_congr (adjacency_reach _ _ _).symm)
  have hs := ordinal_nonreach_iff_short_replay (adjacencyStep (ordinalEdge d)) s z
    (stutteringEdge (ordinalEdge d)) (stutteringEdge_exact (ordinalEdge d))
  constructor
  · intro h
    obtain ⟨tr,hL,h⟩ := hs.mp (he.mp h)
    exact ⟨tr,hL.trans (initialRank_polynomial v (v-1) (Nat.sub_le v 1)),h⟩
  · rintro ⟨tr,_,hr⟩
    exact (dagMembership_exact d hn hm).mp ((run_iff_replay _ _ _).mpr ⟨tr,hr⟩)

theorem dagMembership_registers (n m l : ℕ) (h : n+m+2≤2^l) :
    let v := vertexWidth n m (n^2-1)
    Fintype.card ((Layout v (Fin v) × Choice (Fin v)) × ConfigEmitter n m (n^2-1))≤
      2^(210*l+100) := by
  let v := vertexWidth n m (n^2-1)
  have hv : v≤2^(9*l+3) := by
    have hp := (vertexWidth_bound n m).trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h 9))
    rw [←pow_mul,Nat.mul_comm l 9] at hp
    rw [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm]
    exact hp.trans (Nat.mul_le_mul_right _ (by decide))
  have hC := controller_bits v (9*l+3) hv
  have hChoice : Fintype.card (Choice (Fin v))≤2^(9*l+5) := by
    simp only [Choice,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    rw [show 9*l+5=9*l+3+2 by omega,pow_add]
    have hp : 1≤(2:ℕ)^(9*l+3) := Nat.pow_pos (by decide)
    norm_num
    omega
  have hEmit := config_emit_bits n m l h
  change Fintype.card ((Layout v (Fin v) × Choice (Fin v)) × ConfigEmitter n m (n^2-1))≤_
  rw [Fintype.card_prod,Fintype.card_prod]
  have hp := Nat.mul_le_mul (Nat.mul_le_mul hC hChoice) hEmit
  rw [←pow_add,←pow_add] at hp
  refine hp.trans ?_
  apply Nat.pow_le_pow_right (by decide)
  omega

end P13.Diagnostics.Indexed
