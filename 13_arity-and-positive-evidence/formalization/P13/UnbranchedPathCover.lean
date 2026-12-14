import P13.UnbranchedInternalPath
import P13.BoundedRegular

/-! Join the short cyclic descriptions of the successive SCCs. A
component exit strictly decreases the finite size of the reachable
set, so the number of blocks is bounded by the original state set. -/
namespace P13.Diagnostics
open P11.FixedTyping P11.FixedTyping.LabelledGraph

variable {A V : Type*} (step : V→A→V)

private theorem split_exit {p : V} {w : List A} (h : ¬Returnable step p w) :
    ∃ (u : List A) (a : A) (v : List A), w=u++a::v ∧ Returnable step p u ∧
      ¬Reach step (step (read step p u) a) p := by
  classical
  induction w generalizing p with
  | nil => exact (h ⟨[],rfl⟩).elim
  | cons b w ih =>
    let q := step p b
    by_cases hQ : Reach step q p
    · have hFail : ¬Returnable step q w := fun he => h (he.trans hQ)
      obtain ⟨u,a,v,rfl,hU,hNo⟩ := ih hFail
      refine ⟨b::u,a,v,rfl,?_,?_⟩
      · exact hU.trans hQ
      · intro he
        exact hNo (he.trans (show Reach step p q from ⟨[b],rfl⟩))
    · exact ⟨[],b,w,rfl,⟨[],rfl⟩,hQ⟩

def TraceAllowed (P : V→Prop) (p : V) (w : List A) : Prop :=
  ∀ u v, w=u++v → P (read step p u)

theorem trace_start {P : V→Prop} {p : V} {w : List A} (h : TraceAllowed step P p w) :
    P p := h [] w rfl

theorem trace_suffix {P : V→Prop} {p : V} {u v : List A}
    (h : TraceAllowed step P p (u++v)) : TraceAllowed step P (read step p u) v := by
  intro a b he
  rw [←read_append]
  exact h (u++a) b (by rw [he,List.append_assoc])

private theorem bounded_append {c k j : ℕ} {u v : Word A}
    (hu : BoundedShape c k u) (hv : BoundedShape c j v) : BoundedShape c (k+j) (u*v) := by
  obtain ⟨ps,hpl,hP,rfl⟩ := hu
  obtain ⟨qs,hql,hQ,rfl⟩ := hv
  refine ⟨ps++qs,?_,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hpl hql
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact hP p hp
    · exact hQ p hp
  · simp only [Scan.product,List.map_append,List.prod_append]

noncomputable def reachableSet [Fintype V] (p : V) : Finset V := by
  classical
  exact Finset.univ.filter (Reach step p)

theorem reachableSet_exact [Fintype V] (p q : V) :
    q∈reachableSet step p ↔ Reach step p q := by
  classical
  simp [reachableSet]

theorem reach_size_decreases [Fintype V] {p q : V}
    (hP : Reach step p q) (hQ : ¬Reach step q p) :
    (reachableSet step q).card<(reachableSet step p).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro z hz
    exact (reachableSet_exact step _ _).mpr (hP.trans ((reachableSet_exact step _ _).mp hz))
  · intro he
    have hp : p∈reachableSet step p := (reachableSet_exact step p p).mpr ⟨[],rfl⟩
    exact hQ ((reachableSet_exact step q p).mp (he.symm ▸ hp))

theorem trace_bounded [Fintype V] (P : V→Prop) (hNo : ∀ p, P p → NoBranchAround step p)
    (p : V) (w : List A) (hp : TraceAllowed step P p w) :
    BoundedShape (Fintype.card V) (4*(reachableSet step p).card) (FreeMonoid.ofList w) := by
  classical
  have aux (fuel : ℕ) : ∀ p w, (reachableSet step p).card=fuel →
      TraceAllowed step P p w → BoundedShape (Fintype.card V) (4*fuel) (FreeMonoid.ofList w) := by
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro p w hFuel hp
      have hp0 := trace_start step hp
      have hpSelf : p∈reachableSet step p := (reachableSet_exact step p p).mpr ⟨[],rfl⟩
      have hp1 : 0<fuel := hFuel ▸ Finset.card_pos.mpr ⟨p,hpSelf⟩
      by_cases hW : Returnable step p w
      · obtain ⟨ps,hL,hB,hE⟩ := within_scc_bounded step (hNo p hp0) hW
        exact ⟨ps,by omega,hB,hE⟩
      · obtain ⟨u,a,v,hw,hU,hExit⟩ := split_exit step hW
        let q := step (read step p u) a
        have hPQ : Reach step p q := ⟨u++[a],by rw [read_append]; rfl⟩
        have hSize := reach_size_decreases step hPQ hExit
        rw [hFuel] at hSize
        have hPref : BoundedShape (Fintype.card V) 3 (FreeMonoid.ofList u) :=
          within_scc_bounded step (hNo p hp0) hU
        have hA : BoundedShape (Fintype.card V) 1 (FreeMonoid.of a) := by
          have hc : 0<Fintype.card V := @Fintype.card_pos _ _ ⟨p⟩
          refine ⟨[(FreeMonoid.of a,1)],by simp,?_,by simp [Scan.product]⟩
          intro x hx
          obtain rfl := List.mem_singleton.mp hx
          simpa only [FreeMonoid.length_of] using hc
        have hQ : TraceAllowed step P q v := by
          have he : w=(u++[a])++v := by rw [hw,List.append_assoc,List.singleton_append]
          have hh := trace_suffix step (he ▸ hp)
          simpa only [read_append,read_cons,read_nil] using hh
        have hTail := ih (reachableSet step q).card hSize q v rfl hQ
        have hh := bounded_append hPref (bounded_append hA hTail)
        obtain ⟨ps,hL,hB,hE⟩ := hh
        refine ⟨ps,by omega,hB,?_⟩
        rw [hE,hw,FreeMonoid.ofList_append,FreeMonoid.ofList_cons]
  exact aux _ p w rfl hp

theorem transient_bounded_shape {Q S : Type*} [Fintype Q] [Semigroup S] [Fintype S]
    (T : ReadingAction S Q) (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : FibreCondition K s) (w : PosWord A) (hw : s w∉K.carrier) :
    BoundedShape (Fintype.card (Q×Q)) (4*Fintype.card (Q×Q)) w.val := by
  let d := T.step s
  let step := pairStep d
  have hNo (p : Q×Q) (hP : Mergeable d p) : NoBranchAround step p := by
    intro q hR hBack hBranch
    have hQ := hP.of_mutually_reachable hBack
    exact ((T.fibreCondition_failure_iff_pair_branch K s onto).mpr ⟨q,hQ,hBranch⟩) hF
  obtain ⟨p,hP⟩ := (transient_iff_path T K s onto w).mp hw
  obtain ⟨ps,hL,hB,hE⟩ := trace_bounded step (Mergeable d) hNo p w.val.toList hP
  exact ⟨ps,hL.trans (Nat.mul_le_mul_left 4 (Finset.card_le_univ _)),hB,hE.trans (FreeMonoid.ofList_toList _)⟩

theorem transient_bounded_regular [Finite A] {Q S : Type*} [Fintype Q] [Semigroup S] [Fintype S]
    (T : ReadingAction S Q) (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : FibreCondition K s) :
    ∃ (R : RegularExpression A) (basis : List (Word A)),
      (∀ w : Word A, w.toList∈R.matches' → Collect.Fits basis w) ∧
      ∀ w : PosWord A, s w∉K.carrier → w.val.toList∈R.matches' := by
  obtain ⟨Reg,hR⟩ := bounded_shape_is_regular (A:=A) (Fintype.card (Q×Q)) (4*Fintype.card (Q×Q))
  obtain ⟨bs,hB⟩ := Collect.all_bounded_shape_fit (A:=A) (Fintype.card (Q×Q)) (4*Fintype.card (Q×Q))
  exact ⟨Reg,bs,fun w hW => hB _ ((hR _).mp hW),fun w hw => (hR _).mpr
    (transient_bounded_shape T K s onto hF w hw)⟩

end P13.Diagnostics
