import P13.PhysicalCounting.TwoTrackDeterministicCall
import P13.PhysicalCounting.TwoTrackCommandPad

/-! Use the callee's actual returned control to admit or reject the
continuation. The discarded arm goes to a genuine rejecting state. -/
namespace P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph
open CommandLoop

def guardPC {q r : ℕ} (allow : Fin q→Bool) (resume : Fin q→Fin r) (p : Fin q) : Fin (r+1) :=
  if allow p then (resume p).castLE (Nat.le_succ _) else Fin.last r

def guardedCall {q r : ℕ} (M : Source q 1) (K : Source r 2) (exit allow : Fin q→Bool)
    (resume : Fin q→Fin r) :=
  compile (link (singleChoice M 2) (pad (Nat.le_succ r) K) exit (guardPC allow resume))

private theorem padding_last_rejects {r n : ℕ} (K : Source r 2)
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (as : List (Fin 2)) :
    read (step (pad (Nat.le_succ r) K) x) (some (some (Fin.last r,i,b,t))) as≠none := by
  have hR (w : List (Fin 2)) : read (step (pad (Nat.le_succ r) K) x) (some none) w=some none := by
    induction w with
    | nil => rfl
    | cons a w ih => exact ih
  cases as with
  | nil => intro h; cases h
  | cons a as =>
    have h : step (pad (Nat.le_succ r) K) x (some (some (Fin.last r,i,b,t))) a=some none := by
      simp [step,pad]
    rw [read_cons,h,hR]
    intro h'; cases h'

theorem compiled_guarded_call_iff {q r n k : ℕ} (M : Source q 1) (K : Source r 2)
    (exit allow : Fin q→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p : Config q n} {pc : Fin q} {i : Fin (n+2)} {b : ℕ} {t : ℕ→Symbol} {as : List (Fin 1)}
    (h : FirstExit M x exit p as (some (some (pc,i,b,t)))) (hS : BoundedTrace M x k p as) :
    let L := guardedCall M K exit allow resume
    let start := encode (mapConfig leftPC p)
    let entry : Config r n := some (some (resume pc,i,b,t))
    (∃ w, Within L x (2*k+1) start w ∧ read (unboundedStep L x) start w=none) ↔
      allow pc=true ∧ ∃ v, BoundedTrace K x k entry v ∧ read (step K x) entry v=none := by
  let hle : r≤r+1 := Nat.le_succ r
  let P := pad hle K
  let entry : Config r n := some (some (resume pc,i,b,t))
  have hCall := compiled_deterministic_call_iff M P exit (guardPC allow resume) x 0 h hS
  apply hCall.trans
  by_cases hg : allow pc=true
  · have hEntry : resumeConfig (guardPC allow resume) (some (some (pc,i,b,t)))=
        mapConfig (Fin.castLE hle) entry := by simp [guardPC,resumeConfig,mapConfig,entry,hg]
    rw [hEntry]
    simp only [P,hg,true_and,pad_bounded_iff,pad_replay,mapConfig_none,entry]
  · have hEntry : resumeConfig (guardPC allow resume) (some (some (pc,i,b,t)))=
        some (some (Fin.last r,i,b,t)) := by simp [guardPC,resumeConfig,mapConfig,hg]
    rw [hEntry]
    refine ⟨?_,fun h' => (hg h'.1).elim⟩
    rintro ⟨w,_,hw⟩
    exact (padding_last_rejects K x i b t w hw).elim

end P11.Complexity.WorkTape.TwoTrack
