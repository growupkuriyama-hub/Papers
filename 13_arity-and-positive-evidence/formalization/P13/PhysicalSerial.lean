import P13.PhysicalFirstExitLink

/-! Linear composition of aligned physical calls. Each call returns
to the same head coordinates; its return state need not have any
special syntactic form. The composed controller stops at the first
exit of the last call and charges each intervening handoff exactly. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack

structure AlignedRoutine where
  control : ℕ
  code : Source control 1
  stop : Fin control→Bool

def alignedAt {q n : ℕ} (p : Fin q) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol) : Config q n :=
  some (some (p,i,j,t))

def AlignedRoutine.thenCall (a b : AlignedRoutine) : AlignedRoutine where
  control := a.control+b.control
  code := link a.code b.code a.stop (fun _ => b.code.initial)
  stop := secondExit b.stop

def AlignedRoutine.skip : AlignedRoutine where
  control := 1
  code := ⟨0,fun _ _ _ _ => .accept⟩
  stop := fun _ => true

def serialCalls : List AlignedRoutine→AlignedRoutine
  | [] => .skip
  | a::as => a.thenCall (serialCalls as)

structure AlignedRun {n : ℕ} (M : AlignedRoutine) (input : Fin n→Bool) (i : Fin (n+2))
    (j cap time : ℕ) (before after : ℕ→Symbol) : Prop where
  trace : ∃ (pc : Fin M.control) (w : List (Fin 1)),
    w.length≤time ∧
    BoundedTrace M.code input cap (alignedAt M.code.initial i j before) w ∧
    FirstExit M.code input M.stop (alignedAt M.code.initial i j before) w (alignedAt pc i j after)

theorem AlignedRun.then {n : ℕ} {a b : AlignedRoutine} {x : Fin n→Bool} {i : Fin (n+2)}
    {j cap K L : ℕ} {t u z : ℕ→Symbol}
    (h : AlignedRun a x i j cap K t u) (g : AlignedRun b x i j cap L u z) :
    AlignedRun (a.thenCall b) x i j cap (K+1+L) t z := by
  obtain ⟨p,as,hA,hAS,hAE⟩ := h.trace
  obtain ⟨q,bs,hB,hBS,hBE⟩ := g.trace
  have mid : resumeConfig (fun (_ : Fin a.control) => b.code.initial) (alignedAt p i j u)=
      alignedAt b.code.initial i j u := rfl
  obtain ⟨hS,_⟩ := hAE.chain_bounded a.code b.code a.stop (fun _ => b.code.initial) x
    (0 : Fin 1) hAS (mid.symm ▸ hBS)
  have hE := linked_first_exit a.code b.code a.stop b.stop (fun _ => b.code.initial) x
    (0 : Fin 1) hAE (mid.symm ▸ hBE)
  exact ⟨⟨rightPC q,as++0::bs,by simp only [List.length_append,List.length_cons]; omega,hS,hE⟩⟩

theorem aligned_skip {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (j cap : ℕ) (hj : j≤cap)
    (t : ℕ→Symbol) : AlignedRun .skip x i j cap 0 t t :=
  ⟨⟨AlignedRoutine.skip.code.initial,[],by simp,.nil hj,.done rfl⟩⟩

inductive AlignedSchedule {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (j cap : ℕ) :
    List AlignedRoutine→ℕ→(ℕ→Symbol)→(ℕ→Symbol)→Prop
  | nil {t} : AlignedSchedule x i j cap [] 0 t t
  | cons {p ps k l t u z} : AlignedRun p x i j cap k t u→
      AlignedSchedule x i j cap ps l u z→AlignedSchedule x i j cap (p::ps) (k+1+l) t z

theorem AlignedSchedule.replay {n : ℕ} {x : Fin n→Bool} {i : Fin (n+2)} {j cap : ℕ}
    {ps : List AlignedRoutine} {K : ℕ} {t z : ℕ→Symbol}
    (h : AlignedSchedule x i j cap ps K t z) (hj : j≤cap) :
    AlignedRun (serialCalls ps) x i j cap K t z := by
  induction h with
  | nil => exact aligned_skip _ _ _ _ hj _
  | cons h₁ _ ih => exact h₁.then ih

end P13.Diagnostics.Indexed.PhysicalAdapter
