import P13.PhysicalScanOracle

/-! Prepare a fixed set of scratch registers from distinct,
protected caller fields. The copy program and the query execute
on the same actual tape, with an exact aligned handoff. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def copyRoutine {C : ℕ} (zero : Fin C) (plan : List (Fin C×Fin C)) : AlignedRoutine :=
  ⟨(plan.length+1)*Wide.size C,drive (copyPlan zero plan),nodeExit (copyPlanExit plan)⟩

theorem copy_routine_first {C n : ℕ} (zero : Fin C) (plan : List (Fin C×Fin C))
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    ∃ u, AlignedRun (copyRoutine zero plan) x i (b+1) (b+1+C*ws.length)
        (plan.length*(4*(C*ws.length)+3)) t u ∧
      Rows u (b+1) (runCopies plan ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨as,u,hT,hS,hE,hRows',hKeep⟩ := copy_plan_first zero plan x i b t ws hL hRows hR
  let D := copyPlan zero plan
  let pc := drivePC (C:=C) (Fin.last plan.length) ((D.cmd (Fin.last plan.length)).macro (c:=1)).initial
  exact ⟨u,⟨⟨pc,as,hT,hS,hE⟩⟩,hRows',(hKeep b (.inl le_rfl)).trans hL,
    (hKeep _ (.inr (by omega))).trans hR⟩

theorem prepare_copy_destination {C : ℕ} (plan : List (Fin C×Fin C)) (ws : List (Row C))
    (hD : (plan.map Prod.snd).Nodup) (hP : ∀ x∈plan,∀ k∈plan,x.1≠k.2)
    (e : Fin C×Fin C) (he : e∈plan) : column e.2 (runCopies plan ws)=column e.1 ws := by
  induction plan generalizing ws with
  | nil => exact (List.not_mem_nil he).elim
  | cons a plan ih =>
    rcases a with ⟨f,g⟩
    change column e.2 (runCopies plan (evaluate .copy f g false ws).2)=_
    have ⟨hFresh,hTail⟩ := List.nodup_cons.mp hD
    rcases List.mem_cons.mp he with rfl|he'
    · have hh : ∀ ab∈plan, g≠ab.2 := by
        intro ab hab hEq
        exact hFresh (List.mem_map.mpr ⟨ab,hab,hEq.symm⟩)
      exact (runCopies_protect plan _ g hh).trans (copy_destination f g false ws)
    · exact (ih _ hTail (fun a ha k hk => hP a (.tail _ ha) k (.tail _ hk)) he').trans
        (other_column .copy f g e.1 false ws (hP e (.tail _ he') (f,g) (by simp)))

def parameterCopies {C : ℕ} (e : Fin CellWorkSize↪Fin C)
    (zero stride fuel p width one q : Fin C) : List (Fin C×Fin C) :=
  [(zero,e 0),(stride,e 5),(fuel,e 9),(p,e 10),(width,e 11),(one,e 12),(q,e 13)]

theorem parameter_copy_exact {C : ℕ} (e : Fin CellWorkSize↪Fin C)
    (zero stride fuel p width one q : Fin C) (ws : List (Row C))
    (hz : zero∉Set.range e) (hs : stride∉Set.range e) (hf : fuel∉Set.range e)
    (hp : p∉Set.range e) (hw : width∉Set.range e) (ho : one∉Set.range e) (hq : q∉Set.range e) :
    let ps := parameterCopies e zero stride fuel p width one q
    let out := runCopies ps ws
    (∀ a∈ps,column a.2 out=column a.1 ws) ∧
      (∀ k,k∉Set.range e → column k out=column k ws) := by
  let slots : List (Fin CellWorkSize) := [0,5,9,10,11,12,13]
  have hSlots : slots.Nodup := by decide
  have hD : ((parameterCopies e zero stride fuel p width one q).map Prod.snd).Nodup :=
    show (slots.map e).Nodup from hSlots.map e.injective
  have hOut : ∀ ab∈parameterCopies e zero stride fuel p width one q, ab.1∉Set.range e := by
    intro ab ha
    simp only [parameterCopies,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact hz | exact hs | exact hf | exact hp | exact hw | exact ho | exact hq
  have hIn : ∀ ab∈parameterCopies e zero stride fuel p width one q, ab.2∈Set.range e := by
    intro ab ha
    simp only [parameterCopies,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨_,rfl⟩
  exact ⟨fun a ha => prepare_copy_destination _ ws hD
    (fun x hx k hk he => hOut x hx (he.symm ▸ hIn k hk)) a ha,
    fun k hk => runCopies_protect _ ws k (fun ab ha he => hk (he.symm ▸ hIn ab ha))⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
